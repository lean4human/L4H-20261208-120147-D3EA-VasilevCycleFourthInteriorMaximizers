-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry

open D5.S3.Combinatorics.Graph.PowerGraphs

private theorem vasilevCycleFourthEdgeCount_eq {m : ℕ} (U : Finset (Fin (m + 8))) :
    vasilevCycleFourthEdgeCount U = CycleFourthIsoperimetry.edgeCount U := by
  unfold vasilevCycleFourthEdgeCount CycleFourthIsoperimetry.edgeCount
  refine congrArg Finset.card (Finset.ext ?_)
  intro e
  simp only [SimpleGraph.mem_edgeFinset]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn k hk hkn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 8 := ⟨n - 8, by omega⟩
  constructor
  · simpa only [vasilevCycleFourthEdgeCount_eq] using
      CycleFourthIsoperimetry.attains_bound m k hk hkn
  · intro U hU
    subst k
    have hten : m = 2 ↔ m + 8 = 10 := by omega
    simpa only [vasilevCycleFourthEdgeCount_eq, vasilevCycleFourthIsInterval,
      CycleSquareIsoperimetry.IsInterval, CycleFourthIsoperimetry.IsAntipodalTransversal,
      hten] using CycleFourthIsoperimetry.classification U hk hkn
