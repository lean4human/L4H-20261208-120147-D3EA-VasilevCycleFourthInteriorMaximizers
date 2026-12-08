import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Metric

/-- The fourth power of the cycle, defined by shortest-walk distance. -/
def vasilevCycleFourth (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (SimpleGraph.cycleGraph n).edist x y ≤ 4
  symm.symm x y h := ⟨h.1.symm, by simpa only [SimpleGraph.edist_comm] using h.2⟩
  loopless.irrefl x h := h.1 rfl

/-- The number of undirected edges in the subgraph induced by (U). -/
noncomputable def vasilevCycleFourthEdgeCount {n : ℕ} (U : Finset (Fin n)) : ℕ := by
  classical
  exact ((vasilevCycleFourth n).induce (U : Set (Fin n))).edgeFinset.card

/-- A cyclic translate of the first (U.card) vertices. -/
def vasilevCycleFourthIsInterval {n : ℕ} [NeZero n] (U : Finset (Fin n)) : Prop :=
  ∃ a : Fin n, ∀ i : Fin n, a + i ∈ U ↔ i.val < U.card

/-- The maximum and all equality cases in the interior size range for the fourth power. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (hn : 10 ≤ n) (k : ℕ), 5 ≤ k → k ≤ n - 5 →
    letI : NeZero n := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 10) hn)⟩
    (∃ U : Finset (Fin n), U.card = k ∧ vasilevCycleFourthEdgeCount U = 4 * k - 10) ∧
      ∀ U : Finset (Fin n), U.card = k →
        vasilevCycleFourthEdgeCount U ≤ 4 * k - 10 ∧
          (vasilevCycleFourthEdgeCount U = 4 * k - 10 ↔
            (11 ≤ n ∧ vasilevCycleFourthIsInterval U) ∨
              (n = 10 ∧ ∀ x : Fin n, x ∈ U ↔ x + 5 ∉ U))
