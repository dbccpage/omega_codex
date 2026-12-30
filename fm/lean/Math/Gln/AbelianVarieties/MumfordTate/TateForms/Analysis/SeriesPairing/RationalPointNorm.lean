import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ThetaGrowth

open Complex Matrix Fintype Metric
noncomputable section
namespace MumfordTateTateForms.LU

theorem norm_rationalPoint_le_one {s N : ℕ} [NeZero N] (x : Fin s → ZMod N) : ‖rc (pt N x)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hv : ((x i).val : ℝ) < N := by exact_mod_cast ZMod.val_lt (x i)
  simp only [rc, pt, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity), div_le_one hN]
  exact hv.le

theorem most_ball {κ : Type} [Fintype κ] {n s : ℕ} (A : κ → (Fin n → ℂ) × (Fin s → ℂ) → ℂ) (h : ∀ k x, AnalyticAt ℂ (A k) (0, x)) (ne : ∀ k, ∃ x, A k (0, x) ≠ 0) :
    ∃ M r₀ : ℝ, 1 ≤ M ∧ 0 < r₀ ∧ (∀ k x, ‖x‖ ≤ 1 → ∀ p ∈ closedBall (0, x) r₀, AnalyticAt ℂ (A k) p ∧ ‖A k p‖ ≤ M) ∧
      ∀ ε > (0 : ℝ), ∃ η r : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < r ∧ r ≤ r₀ ∧ r ≤ 1 ∧ ∀ᶠ N : ℕ in Filter.atTop,
        (Set.ncard {x : Fin s → ZMod N | ∃ k, ∃ p ∈ closedBall (0, rc (pt N x)) r, ‖A k p‖ < η} : ℝ) ≤ ε * N ^ s := by
  classical
  set K : Set ((Fin n → ℂ) × (Fin s → ℂ)) := (fun x => ((0 : Fin n → ℂ), x)) '' closedBall 0 1 with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image (by fun_prop)
  set U : Set ((Fin n → ℂ) × (Fin s → ℂ)) := ⋂ k, {p | AnalyticAt ℂ (A k) p} with hU
  have hUo : IsOpen U := isOpen_iInter_of_finite fun k => isOpen_analyticAt ℂ (A k)
  have hKU : K ⊆ U := by
    rintro _ ⟨x, -, rfl⟩
    exact Set.mem_iInter.2 fun k => h k x
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open hUo hKU
  set C := cthickening δ K with hC
  have hCc : IsCompact C := hKc.cthickening
  have han : ∀ k, ∀ p ∈ C, AnalyticAt ℂ (A k) p := fun k p hp => Set.mem_iInter.1 (hδU hp) k
  have hcont : ∀ k, ContinuousOn (A k) C := fun k p hp => (han k p hp).continuousAt.continuousWithinAt
  have hKC : K ⊆ C := self_subset_cthickening K
  have hball : ∀ x : Fin s → ℂ, ‖x‖ ≤ 1 → closedBall ((0 : Fin n → ℂ), x) δ ⊆ C := by
    intro x hx p hp
    exact mem_cthickening_of_dist_le p (0, x) δ K ⟨x, mem_closedBall_zero_iff.2 hx, rfl⟩ hp
  have hbd : ∀ k, ∃ B : ℝ, ∀ p ∈ C, ‖A k p‖ ≤ B := fun k => hCc.exists_bound_of_continuousOn (hcont k)
  choose B hB using hbd
  refine ⟨1 + ∑ k, |B k|, δ, ?_, hδ, ?_, ?_⟩
  · have : 0 ≤ ∑ k, |B k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    linarith
  · intro k x hx p hp
    refine ⟨han k p (hball x hx hp), ?_⟩
    have h1 := hB k p (hball x hx hp)
    have h2 : |B k| ≤ ∑ j, |B j| := Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ k)
    linarith [le_abs_self (B k)]
  intro ε hε
  have hF : ∀ k, ∃ η > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop,
      (Set.ncard {m : Fin s → ZMod N | ‖A k (0, rc (pt N m))‖ < η} : ℝ) ≤ ε / (card κ + 1) * N ^ s := by
    intro k
    obtain ⟨x, hx⟩ := ne k
    refine MumfordTateTateForms.LG.mostTorsionFarFromZeros_holds s (fun y => A k (0, y)) ?_ ?_ (ε / (card κ + 1)) (by positivity)
    · intro y _
      exact (h k y).comp (analyticAt_const.prod analyticAt_id)
    · intro h0
      exact hx (congrFun h0 x)
  choose η' hη' hev using hF
  have hev0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t ∧ t ≤ 1 ∧ ∀ k, t ≤ η' k := by
    refine (eventually_mem_nhdsWithin).and ((Filter.Eventually.and ?_ (Filter.eventually_all.2 fun k => ?_)))
    · exact nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
    · exact nhdsWithin_le_nhds (Iic_mem_nhds (hη' k))
  obtain ⟨t, ht0, ht1, htk⟩ := hev0.exists
  have hη : (0 : ℝ) < t / 2 := by positivity
  have hev1 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < r ∧ r ≤ δ ∧ r ≤ 1 ∧
      ∀ k, ∀ p ∈ C, ∀ q ∈ C, dist p q ≤ r → dist (A k p) (A k q) < t / 2 := by
    have e1 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r ≤ δ := nhdsWithin_le_nhds (Iic_mem_nhds hδ)
    have e2 : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0), r ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
    refine (eventually_mem_nhdsWithin).and (e1.and (e2.and (Filter.eventually_all.2 fun k => ?_)))
    obtain ⟨d, hd, hdk⟩ := Metric.uniformContinuousOn_iff.1 (hCc.uniformContinuousOn_of_continuous (hcont k)) (t / 2) hη
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hd)] with r hr p hp q hq hpq
    exact hdk p hp q hq (lt_of_le_of_lt hpq hr)
  obtain ⟨r, hr0, hrδ, hr1, hrk⟩ := hev1.exists
  refine ⟨t / 2, r, hη, by linarith, hr0, hrδ, hr1, ?_⟩
  filter_upwards [Filter.eventually_all.2 hev, Filter.eventually_ge_atTop 1] with N hN hN1
  haveI : NeZero N := ⟨by omega⟩
  have hsub : {x : Fin s → ZMod N | ∃ k, ∃ p ∈ closedBall (0, rc (pt N x)) r, ‖A k p‖ < t / 2} ⊆
      ⋃ k ∈ (Finset.univ : Finset κ), {m : Fin s → ZMod N | ‖A k (0, rc (pt N m))‖ < η' k} := by
    rintro m ⟨k, p, hp, hpk⟩
    simp only [Set.mem_iUnion]
    refine ⟨k, Finset.mem_univ k, ?_⟩
    have hy := norm_rationalPoint_le_one m
    have hq : ((0 : Fin n → ℂ), rc (pt N m)) ∈ C := hKC ⟨rc (pt N m), mem_closedBall_zero_iff.2 hy, rfl⟩
    have hpC : p ∈ C := hball _ hy (closedBall_subset_closedBall hrδ hp)
    have hd := hrk k p hpC _ hq (mem_closedBall.1 hp)
    rw [dist_eq_norm] at hd
    have h3 := norm_sub_norm_le (A k (0, rc (pt N m))) (A k p)
    rw [norm_sub_rev] at h3
    show ‖A k (0, rc (pt N m))‖ < η' k
    linarith [htk k]
  have hcard : (card κ : ℝ) * (ε / (card κ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hNs : (0 : ℝ) ≤ (N : ℝ) ^ s := by positivity
  calc (Set.ncard {x : Fin s → ZMod N | ∃ k, ∃ p ∈ closedBall (0, rc (pt N x)) r, ‖A k p‖ < t / 2} : ℝ)
      ≤ ((⋃ k ∈ (Finset.univ : Finset κ), {m : Fin s → ZMod N | ‖A k (0, rc (pt N m))‖ < η' k}).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard hsub
    _ ≤ ∑ k, ({m : Fin s → ZMod N | ‖A k (0, rc (pt N m))‖ < η' k}.ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _k : κ, ε / (card κ + 1) * N ^ s := Finset.sum_le_sum fun k _ => hN k
    _ = (card κ : ℝ) * (ε / (card κ + 1)) * N ^ s := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ ε * N ^ s := mul_le_mul_of_nonneg_right hcard hNs

theorem norm_pt {s N : ℕ} [NeZero N] (x : Fin s → ZMod N) : ‖rc (pt N x)‖ ≤ 1 ∧ ∀ m : Fin s → ℤ, (fun i => (m i : ZMod N)) = x → ∃ l, rq N m = rc (pt N x) + zc l := by
  refine ⟨norm_rationalPoint_le_one x, fun m hm => ?_⟩
  subst hm
  refine ⟨fun i => m i / (N : ℤ), funext fun i => ?_⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hval : (((m i : ZMod N)).val : ℤ) = m i % (N : ℤ) := ZMod.val_intCast (m i)
  have hval' : ((((m i : ZMod N)).val : ℕ) : ℂ) = ((m i % (N : ℤ) : ℤ) : ℂ) := by
    rw [← hval, Int.cast_natCast]
  have key : (m i : ℂ) = (N : ℂ) * ((m i / (N : ℤ) : ℤ) : ℂ) + ((m i % (N : ℤ) : ℤ) : ℂ) := by
    have e := Int.mul_ediv_add_emod (m i) (N : ℤ)
    calc (m i : ℂ) = (((N : ℤ) * (m i / (N : ℤ)) + m i % (N : ℤ) : ℤ) : ℂ) := by rw [e]
      _ = _ := by rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  simp only [rq, rc, pt, zc, Pi.add_apply, Complex.ofReal_div, Complex.ofReal_natCast]
  rw [hval', key, add_div, mul_div_cancel_left₀ _ hN]
  ring

end MumfordTateTateForms.LU
