-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry

open D5.S3.Combinatorics.Graph.PowerGraphs
open CycleFourthCertificate (Word State start run cyclicCharge)
open CycleSquareIsoperimetry (IsInterval b b_pos interval_iff_b_eq_one count count_add)
open Finset
open scoped BigOperators Fin.NatCast

-- The transition rules and their soundness are the pinned TrureTuring ones.
open private safe accepts skip cap advance safe_sound rank history inputs run_prefix
  digit_eq_toNat sum_cast_range from
  D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthCertificate
open private ten_equality edgeCount_add_charge color sum_indicator
  edgeCount_eq_cube_add interval_step_four from
  D5.S3.Combinatorics.Graph.PowerGraphs.CycleFourthIsoperimetry

open private interval_deficit edge_deficit complement_size from
  D5.S3.Combinatorics.Graph.PowerGraphs.CycleCubeIsoperimetry

private theorem seed0_safe : safe 0 48 (cap (start 0)) = true := by decide +kernel
private theorem seed1_safe : safe 1 48 (cap (start 1)) = true := by decide +kernel
private theorem seed2_safe : safe 2 48 (cap (start 2)) = true := by decide +kernel
private theorem seed3_safe : safe 3 48 (cap (start 3)) = true := by decide +kernel
private theorem seed4_safe : safe 4 48 (cap (start 4)) = true := by decide +kernel
private theorem seed5_safe : safe 5 48 (cap (start 5)) = true := by decide +kernel
private theorem seed6_safe : safe 6 48 (cap (start 6)) = true := by decide +kernel
private theorem seed7_safe : safe 7 48 (cap (start 7)) = true := by decide +kernel
private theorem seed8_safe : safe 8 48 (cap (start 8)) = true := by decide +kernel
private theorem seed9_safe : safe 9 48 (cap (start 9)) = true := by decide +kernel
private theorem seed10_safe : safe 10 48 (cap (start 10)) = true := by decide +kernel
private theorem seed11_safe : safe 11 48 (cap (start 11)) = true := by decide +kernel
private theorem seed12_safe : safe 12 48 (cap (start 12)) = true := by decide +kernel
private theorem seed13_safe : safe 13 48 (cap (start 13)) = true := by decide +kernel
private theorem seed14_safe : safe 14 48 (cap (start 14)) = true := by decide +kernel
private theorem seed15_safe : safe 15 48 (cap (start 15)) = true := by decide +kernel

private theorem splitCertificate (s : Word) : safe s 48 (cap (start s)) = true := by
  fin_cases s
  · exact seed0_safe
  · exact seed1_safe
  · exact seed2_safe
  · exact seed3_safe
  · exact seed4_safe
  · exact seed5_safe
  · exact seed6_safe
  · exact seed7_safe
  · exact seed8_safe
  · exact seed9_safe
  · exact seed10_safe
  · exact seed11_safe
  · exact seed12_safe
  · exact seed13_safe
  · exact seed14_safe
  · exact seed15_safe

private theorem fourth_interval_attains {m : ℕ} (hm : 0 < m)
    (U : Finset (Fin (m + 8))) (hk : 5 ≤ U.card) (hK : U.card ≤ m + 8 - 5)
    (hi : IsInterval U) : CycleFourthIsoperimetry.edgeCount U = 4 * U.card - 10 := by
  have hb := (interval_iff_b_eq_one U (by omega) (by omega)).mp hi
  have hc := complement_size U (by omega)
  have hd := interval_deficit U (by omega) hc hb
  have he := edge_deficit U
  rw [edgeCount_eq_cube_add hm, interval_step_four U hk hK hi]
  omega

private theorem fourth_attains_bound (m k : ℕ) (hk : 5 ≤ k) (hK : k ≤ m + 8 - 5) :
    ∃ U : Finset (Fin (m + 8)), U.card = k ∧ CycleFourthIsoperimetry.edgeCount U = 4 * k - 10 := by
  let endpoint : Fin (m + 8) := ⟨k, by omega⟩
  let U := Finset.Iio endpoint
  have hcard : U.card = k := Fin.card_Iio endpoint
  have hi : IsInterval U := by
    use 0
    intro i
    rw [zero_add, hcard]
    exact mem_Iio
  have he := fourth_interval_attains (by omega) U (hcard ▸ hk) (hcard ▸ hK) hi
  exact ⟨U, hcard, by rwa [hcard] at he⟩

private theorem cyclicCharge_gt_ten {n : ℕ} (w : Fin (n + 1) → Bool)
    (hlen : 11 ≤ n + 1)
    (hzeros : 5 ≤ ∑ i : Fin (n + 1), (!w i).toNat)
    (hones : 5 ≤ ∑ i : Fin (n + 1), (w i).toNat)
    (hrises : 2 ≤ ∑ i : Fin (n + 1), (w i && !w (i - 1)).toNat) :
    10 < ∑ i : Fin (n + 1), cyclicCharge w i := by
  obtain ⟨hword, hlength, hz, ho, hr, hc⟩ := run_prefix w (n + 1)
  rw [show (↑(n + 1 : ℕ) : Fin (n + 1)) = 0 by simp] at hword
  simp only [digit_eq_toNat] at hz ho hr
  rw [sum_cast_range (fun i => (!w i).toNat)] at hz
  rw [sum_cast_range (fun i => (w i).toNat)] at ho
  rw [sum_cast_range (fun i => (w i && !w (i - 1)).toNat)] at hr
  rw [sum_cast_range (cyclicCharge w)] at hc
  let s := history w 0
  let bs := inputs w (n + 1)
  have hfuel : rank (cap (start s)) < 48 := by
    unfold rank
    omega
  apply Nat.lt_of_not_ge
  intro hcost
  have hl' : 11 ≤ (run (start s) bs).len := hlength ▸ hlen
  have hz' : 5 ≤ (run (start s) bs).zeros := hz ▸ hzeros
  have ho' : 5 ≤ (run (start s) bs).ones := ho ▸ hones
  have hr' : 2 ≤ (run (start s) bs).rises := hr ▸ hrises
  exact safe_sound s bs (start s) 48 hfuel (splitCertificate s) hword (hc ▸ hcost)
    ⟨hword, min_eq_left hl', min_eq_left hz', min_eq_left ho', min_eq_left hr'⟩

private theorem strict_of_noninterval {m : ℕ} (U : Finset (Fin (m + 8)))
    (hlen : 11 ≤ m + 8) (hones : 5 ≤ U.card) (hzeros : 5 ≤ Uᶜ.card)
    (hnot : ¬ IsInterval U) :
    CycleFourthIsoperimetry.edgeCount U < 4 * U.card - 10 := by
  have hones' : (∑ i : Fin (m + 8), (color U i).toNat) = U.card := by
    simp only [color, sum_indicator, count, filter_univ_mem]
  have hzeros' : (∑ i : Fin (m + 8), (!color U i).toNat) = Uᶜ.card := by
    simp only [color, ← decide_not, sum_indicator, count, ← mem_compl, filter_univ_mem]
  have hrises : (∑ i : Fin (m + 8), (color U i && !color U (i - 1)).toNat) = b U := by
    simp only [color, ← decide_not, ← Bool.decide_and, sum_indicator]
    rw [← count_add (fun i => i ∈ U ∧ i - 1 ∉ U) 1]
    simp only [add_sub_cancel_right, and_comm]
    rfl
  have hproper : U.card < m + 8 := by
    have htotal : U.card + Uᶜ.card = m + 8 := by simp
    omega
  have hpositive := b_pos U (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have hne : b U ≠ 1 := fun he => hnot ((interval_iff_b_eq_one U (by omega) hproper).mpr he)
  have hcharge := cyclicCharge_gt_ten (n := m + 7) (color U) hlen (by rwa [hzeros'])
    (by rwa [hones']) (by rw [hrises]; omega)
  have hbalance := edgeCount_add_charge (by omega) U
  change CycleFourthIsoperimetry.edgeCount U + (∑ i : Fin (m + 8), cyclicCharge (color U) i)
    = _ at hbalance
  have hcharge' : 10 < ∑ i : Fin (m + 8), cyclicCharge (color U) i := hcharge
  omega

private theorem classification_with_split_certificate {m : ℕ} (U : Finset (Fin (m + 8)))
    (hk : 5 ≤ U.card) (hK : U.card ≤ m + 8 - 5) :
    CycleFourthIsoperimetry.edgeCount U ≤ 4 * U.card - 10 ∧
      (CycleFourthIsoperimetry.edgeCount U = 4 * U.card - 10 ↔
        (11 ≤ m + 8 ∧ IsInterval U) ∨ CycleFourthIsoperimetry.IsAntipodalTransversal U) := by
  by_cases hm : m = 2
  · subst m
    have hfive : U.card = 5 := by omega
    simpa [hfive] using ten_equality U hfive
  · have hn : 11 ≤ m + 8 := by omega
    have hc : 5 ≤ Uᶜ.card := by
      rw [card_compl, Fintype.card_fin]
      omega
    by_cases hi : IsInterval U
    · have he := fourth_interval_attains (by omega) U hk hK hi
      exact ⟨he.le, fun _ => Or.inl ⟨hn, hi⟩, fun _ => he⟩
    · have hstrict := strict_of_noninterval U hn hk hc hi
      exact ⟨hstrict.le, fun he => (hstrict.ne he).elim,
        fun h => (h.elim (fun h => hi h.2) (fun h => hm h.1)).elim⟩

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
      fourth_attains_bound m k hk hkn
  · intro U hU
    subst k
    have hten : m = 2 ↔ m + 8 = 10 := by omega
    simpa only [vasilevCycleFourthEdgeCount_eq, vasilevCycleFourthIsInterval,
      CycleSquareIsoperimetry.IsInterval, CycleFourthIsoperimetry.IsAntipodalTransversal,
      hten] using classification_with_split_certificate U hk hkn
