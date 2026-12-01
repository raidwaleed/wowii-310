/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
# Proofs of Conjecture 310 and sharpness

The distance layers about a vertex provide a small total dominating set.
Subdivided stars attain the unrounded bound for every number of arms at least two.
The proofs are ported from the Conjecture 310 development in the Formal Conjectures fork.
-/

@[expose] public section

open scoped BigOperators

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- Every vertex has a neighbor in a total dominating set. -/
def IsTotalDominating (G : SimpleGraph V) (D : Set V) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- A total dominating set with exactly `n` vertices. -/
structure IsTotalNDominatingSet (G : SimpleGraph V) (n : ℕ) (D : Finset V) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The minimum size of a total dominating set. -/
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {n | ∃ D : Finset V, G.IsTotalNDominatingSet n D}

/-- The minimum sum of distances from one vertex to all vertices. -/
noncomputable def minTotalDistance (G : SimpleGraph V) : ℕ :=
  sInf (Set.range fun v : V => ∑ w : V, G.dist v w)

end SimpleGraph

namespace Wowii310

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The distance layers give the distance-sum bound unless two vertices suffice. -/
private theorem totalDominationNumber_le_two_or_distance_bound
    (G : SimpleGraph V) [Nontrivial V] (hG : G.Connected) (v : V) :
    G.totalDominationNumber ≤ 2 ∨ 3 * G.totalDominationNumber ≤ 3 + ∑ x : V, G.dist v x := by
  classical
  let A := Finset.univ.filter (fun x => G.Adj v x)
  let B := Finset.univ.filter (fun x => G.dist v x = 2)
  let C := Finset.univ.filter (fun x => 3 ≤ G.dist v x)
  let σ := ∑ x : V, G.dist v x
  change G.totalDominationNumber ≤ 2 ∨ 3 * G.totalDominationNumber ≤ 3 + σ
  choose neighbor hadj using hG.preconnected.exists_adj_of_nontrivial
  have hA : A.Nonempty :=
    ⟨neighbor v, by simp [A, hadj]⟩
  have common (x : B) : ∃ w ∈ A, G.Adj (x : V) w := by
    have hx := (Finset.mem_filter.mp x.property).2
    have hd : G.edist v x = 2 := by
      simpa [hx] using (hG v x).coe_dist_eq_edist.symm
    obtain ⟨w, hw⟩ := (G.edist_eq_two_iff.mp hd).2.2
    obtain ⟨hvw, hxw⟩ := G.mem_commonNeighbors.mp hw
    exact ⟨w, by simp [A, hvw], hxw⟩
  have weighted : A.card + 2 * B.card + 3 * C.card ≤ σ := calc
    _ = (∑ x ∈ A, (1 : ℕ)) + (∑ x ∈ B, (2 : ℕ)) + (∑ x ∈ C, (3 : ℕ)) := by
      simp [Nat.mul_comm]
    _ = ∑ x : V, ((if G.Adj v x then 1 else 0) + (if G.dist v x = 2 then 2 else 0) +
                  (if 3 ≤ G.dist v x then 3 else 0)) := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, A, B, C]
    _ ≤ σ := Finset.sum_le_sum fun x _ => by
      by_cases ha : G.Adj v x
      · simp [ha, G.dist_eq_one_iff_adj.mpr ha]
      · simp only [ha, ite_false, zero_add]
        split_ifs <;> omega
  -- Include the root, neighbors that cover the second layer, and a neighbor of
  -- each vertex at distance at least three.
  have bound (D : Finset V) (hDA : D ⊆ A) (hD : D.Nonempty)
      (hDB : ∀ x ∈ B, ∃ y ∈ D, G.Adj x y) :
      G.totalDominationNumber ≤ 1 + D.card + C.card := by
    let S := insert v (D ∪ C.image neighbor)
    have hdom : G.IsTotalDominating (↑S : Set V) := by
      intro x
      by_cases h0 : x = v
      · subst x
        obtain ⟨y, hy⟩ := hD
        exact ⟨y, by simp [S, hy], (Finset.mem_filter.mp (hDA hy)).2⟩
      by_cases h1 : G.Adj v x
      · exact ⟨v, by simp [S], h1.symm⟩
      have hd := hG.one_lt_dist_of_ne_of_not_adj (Ne.symm h0) h1
      by_cases h2 : G.dist v x = 2
      · obtain ⟨y, hy, hxy⟩ := hDB x (by simp [B, h2])
        exact ⟨y, by simp [S, hy], hxy⟩
      · have hx : x ∈ C := by simp [C]; omega
        have hy : neighbor x ∈ C.image neighbor := Finset.mem_image_of_mem neighbor hx
        exact ⟨neighbor x, Finset.mem_insert_of_mem (Finset.mem_union_right D hy), hadj x⟩
    calc
      G.totalDominationNumber ≤ S.card := Nat.sInf_le ⟨S, ⟨hdom, rfl⟩⟩
      _ ≤ (D ∪ C.image neighbor).card + 1 := Finset.card_insert_le _ _
      _ ≤ D.card + (C.image neighbor).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ 1 + D.card + C.card := by
        have := Finset.card_image_le (s := C) (f := neighbor)
        omega
  by_cases hB : B.Nonempty
  · right
    have usingA := bound A (fun _ hx => hx) hA (fun x hx => common ⟨x, hx⟩)
    choose pick hpA hpAdj using common
    let D := B.attach.image pick
    have hDA : D ⊆ A := by
      intro w hw
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hw
      exact hpA x
    have hD : D.Nonempty := hB.attach.image pick
    have usingB := bound D hDA hD (fun x hx =>
      ⟨pick ⟨x, hx⟩, Finset.mem_image_of_mem pick (B.mem_attach ⟨x, hx⟩), hpAdj ⟨x, hx⟩⟩)
    have hcard : D.card ≤ B.card := Finset.card_attach (s := B) ▸ Finset.card_image_le
    omega
  · left
    -- A shortest walk to a vertex at distance at least three would meet the second layer.
    have hC : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hxDist : 3 ≤ G.dist v x := (Finset.mem_filter.mp hx).2
      obtain ⟨walk, hWalk⟩ := hG.exists_walk_length_eq_dist v x
      have hLen : (walk.take 2).length = 2 := by
        rw [Walk.take_length, inf_eq_left.mpr (by omega)]
      have hDist : G.dist v (walk.getVert 2) = 2 :=
        (length_eq_dist_of_subwalk hWalk (walk.isSubwalk_take 2)).symm.trans hLen
      exact hB ⟨walk.getVert 2, by simp [B, hDist]⟩
    simpa [hC] using bound {neighbor v} (by simp [A, hadj]) (by simp)
      (fun x hx => (hB ⟨x, hx⟩).elim)

/-- Each vertex other than the root contributes at least one to its distance sum. -/
private theorem card_sub_one_le_distSum (G : SimpleGraph V) (hG : G.Connected) (v : V) :
    Fintype.card V - 1 ≤ ∑ x : V, G.dist v x := by
  calc
    _ = ∑ x ∈ Finset.univ.erase v, (1 : ℕ) := by simp [Finset.card_erase_of_mem]
    _ ≤ ∑ x ∈ Finset.univ.erase v, G.dist v x :=
      Finset.sum_le_sum fun x hx => hG.pos_dist_of_ne (Ne.symm (Finset.ne_of_mem_erase hx))
    _ ≤ ∑ x : V, G.dist v x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => Nat.zero_le _)

omit [DecidableEq V] in
/-- A vertex of minimum distance sum exists in a nonempty finite graph. -/
private theorem exists_minTotalDistance (G : SimpleGraph V) [Nonempty V] :
    ∃ v : V, (∑ x : V, G.dist v x) = G.minTotalDistance :=
  Nat.sInf_mem (Set.range_nonempty _)

/--
For a finite connected graph on more than two vertices, the total domination
number is at most the ceiling of one plus one third of the smallest total distance
from a vertex to all vertices.
-/
theorem conjecture310 (G : SimpleGraph V) (hG : G.Connected) (hn : 2 < Fintype.card V) :
    G.totalDominationNumber ≤ ⌈1 + (G.minTotalDistance : ℝ) / 3⌉₊ := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := exists_minTotalDistance G
  rw [← hv]
  rcases totalDominationNumber_le_two_or_distance_bound G hG v with htwo | hscaled
  · have hcard := card_sub_one_le_distSum G hG v
    have hpos : 0 < (∑ x : V, G.dist v x) := by omega
    have hposReal : (0 : ℝ) < ((∑ x : V, G.dist v x : ℕ) : ℝ) := by exact_mod_cast hpos
    have hthree : (0 : ℝ) < 3 := by norm_num
    have hceil : 1 < ⌈1 + ((∑ x : V, G.dist v x : ℕ) : ℝ) / 3⌉₊ :=
      Nat.lt_ceil.mpr (by
        simpa only [Nat.cast_one] using
          (lt_add_of_pos_right (1 : ℝ) (div_pos hposReal hthree)))
    omega
  · have hreal : 3 * (G.totalDominationNumber : ℝ) ≤ 3 + ((∑ x : V, G.dist v x : ℕ) : ℝ) :=
      by exact_mod_cast hscaled
    have hraw : (G.totalDominationNumber : ℝ) ≤ 1 + ((∑ x : V, G.dist v x : ℕ) : ℝ) / 3 :=
      by linarith
    exact_mod_cast hraw.trans (Nat.le_ceil _)

/-- With at least four vertices the ceiling in Conjecture 310 can be dropped. -/
theorem conjecture310_unrounded (G : SimpleGraph V) (hG : G.Connected)
    (hn : 3 < Fintype.card V) :
    3 * G.totalDominationNumber ≤ 3 + G.minTotalDistance := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, hv⟩ := exists_minTotalDistance G
  rw [← hv]
  have hcard := card_sub_one_le_distSum G hG v
  rcases totalDominationNumber_le_two_or_distance_bound G hG v with htwo | hscaled <;> omega

/-- A star with `k` arms, with one vertex inserted on each edge. The center is `none`,
  the inserted vertices are `some (Sum.inl i)`, and the leaves are `some (Sum.inr i)`. -/
def subdividedStar (k : ℕ) : SimpleGraph (Option (Fin k ⊕ Fin k)) where
  Adj
    | none, some (Sum.inl _) => True
    | some (Sum.inl _), none => True
    | some (Sum.inl i), some (Sum.inr j) => i = j
    | some (Sum.inr j), some (Sum.inl i) => i = j
    | _, _ => False
  symm.symm := by
    rintro (_ | u) (_ | v)
    · exact id
    · cases v <;> exact id
    · cases u <;> exact id
    · cases u <;> cases v <;> exact id
  loopless.irrefl := by
    rintro (_ | v)
    · exact id
    · cases v <;> exact id

/-- Every vertex in a subdivided star can be reached from its center. -/
theorem subdividedStar_connected (k : ℕ) : (subdividedStar k).Connected := by
  have fromCenter (v : Option (Fin k ⊕ Fin k)) : (subdividedStar k).Reachable none v := by
    rcases v with _ | (i | i)
    · exact Reachable.refl _
    · exact (show (subdividedStar k).Adj none (some (.inl i)) from trivial).reachable
    · have h₁ : (subdividedStar k).Adj none (some (.inl i)) := trivial
      have h₂ : (subdividedStar k).Adj (some (.inl i)) (some (.inr i)) := rfl
      exact h₁.reachable.trans h₂.reachable
  exact {
    preconnected := fun u v => (fromCenter u).symm.trans (fromCenter v)
    nonempty := ⟨none⟩ }

/-- The total dominating set must contain every inserted vertex and a neighbor of one of them. -/
private theorem subdividedStar_totalDomination_lower (k : ℕ) (hk : 2 ≤ k) :
    k + 1 ≤ (subdividedStar k).totalDominationNumber := by
  let G := subdividedStar k
  let i₀ : Fin k := ⟨0, by omega⟩
  have hUniv : G.IsTotalDominating Set.univ := by
    rintro (_ | (i | i))
    · exact ⟨some (.inl i₀), Set.mem_univ _, trivial⟩
    · exact ⟨none, Set.mem_univ _, trivial⟩
    · exact ⟨some (.inl i), Set.mem_univ _, rfl⟩
  have hnonempty : {n | ∃ D : Finset _, G.IsTotalNDominatingSet n D}.Nonempty :=
    ⟨_, Finset.univ, ⟨by simpa only [Finset.coe_univ] using hUniv, rfl⟩⟩
  obtain ⟨D, hDom, hCount⟩ := Nat.sInf_mem hnonempty
  let middle : Fin k ↪ Option (Fin k ⊕ Fin k) :=
    ⟨fun i => some (Sum.inl i), by intro i j hij; simpa using hij⟩
  let M := Finset.univ.map middle
  have hM : M ⊆ D := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨w, hw, hLeaf⟩ := hDom (some (Sum.inr i))
    have h : w = middle i := by
      rcases w with _ | (j | j)
      · exact False.elim hLeaf
      · change j = i at hLeaf
        subst j
        rfl
      · exact False.elim hLeaf
    exact Finset.mem_coe.mp (h ▸ hw)
  obtain ⟨w, hw, hAdj⟩ := hDom (middle i₀)
  have hwM : w ∉ M := by
    intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp h
    exact hAdj
  have h := Finset.card_le_card (Finset.insert_subset (Finset.mem_coe.mp hw) hM)
  rw [Finset.card_insert_of_notMem hwM] at h
  change (Finset.univ.map middle).card + 1 ≤ D.card at h
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h
  calc
    k + 1 ≤ D.card := h
    _ = G.totalDominationNumber := hCount

/-- The sum of distances from the center is at most three per arm. -/
private theorem subdividedStar_minTotalDistance_upper (k : ℕ) :
    (subdividedStar k).minTotalDistance ≤ 3 * k := by
  let G := subdividedStar k
  calc
    G.minTotalDistance ≤ ∑ v : Option (Fin k ⊕ Fin k), G.dist none v := Nat.sInf_le ⟨none, rfl⟩
    _ ≤ 3 * k := by
      rw [Fintype.sum_option, Fintype.sum_sum_type, G.dist_self, zero_add]
      have h₁ (i : Fin k) : G.dist none (some (.inl i)) ≤ 1 := by
        have ha : G.Adj none (some (.inl i)) := trivial
        exact (G.dist_eq_one_iff_adj.mpr ha).le
      have h₂ (i : Fin k) : G.dist none (some (.inr i)) ≤ 2 := by
        have ha : G.Adj (some (.inl i)) (some (.inr i)) := rfl
        rw [← G.dist_eq_one_iff_adj] at ha
        calc
          _ ≤ G.dist none (some (.inl i)) + G.dist (some (.inl i)) (some (.inr i)) :=
            (subdividedStar_connected k).dist_triangle
          _ ≤ 2 := by rw [ha]; exact Nat.add_le_add_right (h₁ i) 1
      calc
        _ ≤ (∑ _ : Fin k, (1 : ℕ)) + ∑ _ : Fin k, (2 : ℕ) :=
          Nat.add_le_add (Finset.sum_le_sum fun i _ => h₁ i) (Finset.sum_le_sum fun i _ => h₂ i)
        _ = 3 * k := by simp; omega

/-- For `k ≥ 2`, the subdivided `k`-arm star attains the unrounded bound in Conjecture 310. -/
theorem subdividedStar_sharpness (k : ℕ) (hk : 2 ≤ k) :
    (subdividedStar k).Connected ∧
      (subdividedStar k).totalDominationNumber = k + 1 ∧
      (subdividedStar k).minTotalDistance = 3 * k := by
  have hn : 3 < Fintype.card (Option (Fin k ⊕ Fin k)) := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  have hLower := subdividedStar_totalDomination_lower k hk
  have hUpper := subdividedStar_minTotalDistance_upper k
  have hBound := conjecture310_unrounded (subdividedStar k) (subdividedStar_connected k) hn
  exact ⟨subdividedStar_connected k, by omega, by omega⟩

end Wowii310
