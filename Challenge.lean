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

/-!
# A sharp distance bound for total domination

Conjecture 310 of Ermelinda DeLaVina's *Written on the Wall II* bounds the total
domination number of each finite connected simple graph on at least three
vertices by the ceiling of one plus one third of its minimum distance sum.
For four or more vertices the ceiling can be dropped. Subdivided stars attain
the stronger bound.

[Catalog statement](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=182)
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

/--
For a finite connected graph on more than two vertices, the total domination
number is at most the ceiling of one plus one third of the smallest total distance
from a vertex to all vertices.
-/
theorem conjecture310 (G : SimpleGraph V) (hG : G.Connected) (hn : 2 < Fintype.card V) :
    G.totalDominationNumber ≤ ⌈1 + (G.minTotalDistance : ℝ) / 3⌉₊ := by
  sorry

/-- With at least four vertices the ceiling in Conjecture 310 can be dropped. -/
theorem conjecture310_unrounded (G : SimpleGraph V) (hG : G.Connected)
    (hn : 3 < Fintype.card V) :
    3 * G.totalDominationNumber ≤ 3 + G.minTotalDistance := by
  sorry

/-- For `k ≥ 2`, the subdivided `k`-arm star attains the unrounded bound in Conjecture 310. -/
theorem subdividedStar_sharpness (k : ℕ) (hk : 2 ≤ k) :
    (subdividedStar k).Connected ∧
      (subdividedStar k).totalDominationNumber = k + 1 ∧
      (subdividedStar k).minTotalDistance = 3 * k := by
  sorry

end Wowii310
