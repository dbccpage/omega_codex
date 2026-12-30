import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.Statement
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.ZeroSetNull
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.TorsionPointProportion
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.CauchyExponentialSums
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

open Complex Matrix Metric
noncomputable section
namespace MumfordTateTateForms.LG

theorem eventually_ncard_torsion_norm_lt_le {s : ℕ} {f : (Fin s → ℝ) → ℂ} (hf : Continuous f)
    (h : MeasureTheory.volume {x | f x = 0} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ N : ℕ in Filter.atTop,
      (Set.ncard {m : Fin s → ZMod N | ‖f (pt N m)‖ < η} : ℝ) ≤ ε * N ^ s := by
  classical
  obtain ⟨Z, hc, ht, hZ⟩ := exists_shrinking_sets_near_zeroSet hf h
  have ht' : Filter.Tendsto (fun k => MeasureTheory.volume.real (Z k)) Filter.atTop (nhds 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨k, hk⟩ := (ht'.eventually (Iio_mem_nhds hε)).exists
  have hk' : MeasureTheory.volume.real (Z k) < ε := hk
  refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (k + 1)] with N hNk
  have hN : N ≠ 0 := by omega
  haveI : NeZero N := ⟨hN⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hkN : 1 / (N : ℝ) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hNk)
  set Bad := Finset.univ.filter fun P : Fin s → ZMod N => ‖f (pt N P)‖ < 1 / ((k : ℝ) + 1) with hBad
  have hcard : Set.ncard {m : Fin s → ZMod N | ‖f (pt N m)‖ < 1 / ((k : ℝ) + 1)} = Bad.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext P; simp [Bad]
  rw [hcard]
  let C : (Fin s → ZMod N) → Set (Fin s → ℝ) := fun P =>
    Set.univ.pi fun i => Set.Ico (pt N P i) (pt N P i + 1 / N)
  have hfl : ∀ P x, x ∈ C P → ∀ i, ⌊x i * N⌋ = ((P i).val : ℤ) := fun P x hx i => by
    obtain ⟨h1, h2⟩ := hx i trivial
    rw [pt] at h1 h2
    rw [← add_div, lt_div_iff₀ hN'] at h2
    rw [div_le_iff₀ hN'] at h1
    rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨h1, h2⟩
  have hd : Set.PairwiseDisjoint (Bad : Set _) C := fun P _ Q _ hne =>
    Set.disjoint_left.2 fun x h1 h2 => hne (funext fun i => ZMod.val_injective N
      (by exact_mod_cast (hfl P x h1 i).symm.trans (hfl Q x h2 i)))
  have i0 : (0 : ℝ) ≤ 1 / N := by positivity
  have hv : ∀ P, MeasureTheory.volume.real (C P) = (1 / (N : ℝ)) ^ s := fun P => by
    rw [MeasureTheory.Measure.real, Real.volume_pi_Ico_toReal fun i => le_add_of_nonneg_right i0]
    simp
  have hs : ∀ P ∈ Bad, C P ⊆ Z k := fun P hP x hx => by
    have p0 : ∀ i, 0 ≤ pt N P i := fun i => by rw [pt]; positivity
    have p1 : ∀ i, pt N P i + 1 / N ≤ 1 := fun i => by
      rw [pt, ← add_div, div_le_one hN']
      exact_mod_cast ZMod.val_lt (P i)
    refine hZ _ x (pt N P) ⟨fun i => (p0 i).trans (hx i trivial).1,
      fun i => (hx i trivial).2.le.trans (p1 i)⟩ ⟨p0,
      fun i => (le_add_of_nonneg_right i0).trans (p1 i)⟩ ?_ ?_
    · refine le_trans ?_ hkN
      rw [dist_pi_le_iff i0]
      intro i
      obtain ⟨h1, h2⟩ := hx i trivial
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    · exact (Finset.mem_filter.1 hP).2.le
  have hz := (hc k).measure_lt_top (μ := MeasureTheory.volume)
  have hm := MeasureTheory.measureReal_mono (μ := MeasureTheory.volume)
    (Set.iUnion₂_subset hs) hz.ne
  rw [MeasureTheory.measureReal_biUnion_finset hd
    (fun P _ => MeasurableSet.univ_pi fun i => measurableSet_Ico)
    (fun P hP => ((MeasureTheory.measure_mono (hs P hP)).trans_lt hz).ne)] at hm
  simp only [hv, Finset.sum_const, nsmul_eq_mul] at hm
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hk'.le (by positivity))

theorem mostTorsionFarFromZeros_holds : MostTorsionFarFromZeros := by
  intro s F hF hF0 ε hε
  have hd : Differentiable ℂ F := fun z => (hF z (Set.mem_univ z)).differentiableAt
  obtain ⟨z, hz⟩ : ∃ z, F z ≠ 0 := by
    by_contra h; push_neg at h; exact hF0 (funext h)
  have hrc : Continuous (rc : (Fin s → ℝ) → Fin s → ℂ) := by
    show Continuous fun x : Fin s → ℝ => fun i => (x i : ℂ)
    fun_prop
  exact eventually_ncard_torsion_norm_lt_le (f := fun x => F (rc x)) (hd.continuous.comp hrc)
    (zero_set_null hd (exists_real_ne hd ⟨z, hz⟩)) hε

theorem taylorSeries_one_eq_one {σ : Type} [Fintype σ] [DecidableEq σ] :
    tc (fun _ : σ → ℂ => (1 : ℂ)) = 1 := by
  have h0 : ∀ (c : ℂ) (k : σ), partialDerivAt k (fun _ : σ → ℂ => c) = fun _ => 0 := fun c k => by
    funext z; simp [partialDerivAt]
  have hl : ∀ (l : List σ) (a : σ),
      List.foldr partialDerivAt (fun _ : σ → ℂ => (1 : ℂ)) (a :: l) = fun _ => 0 := by
    intro l; induction l with
    | nil => intro a; simp [h0]
    | cons b l ih => intro a; rw [List.foldr_cons, ih b, h0]
  ext d
  rw [coeff_taylorSeries_apply, MvPowerSeries.coeff_one]
  by_cases hd : d = 0
  · subst hd; simp
  · rcases hdl : d.toMultiset.toList with _ | ⟨a, l⟩
    · exfalso; apply hd
      ext i
      have := congrArg (Multiset.count i) (Multiset.toList_eq_nil.1 hdl)
      rw [Finsupp.count_toMultiset, Multiset.count_zero] at this
      simpa using this
    · rw [hl, if_neg hd]; simp

theorem schwarz_norm_sub_le_of_bounded {σ : Type} [Fintype σ] {F : (σ → ℂ) → ℂ} {r M : ℝ}
    (hF : AnalyticOnNhd ℂ F (closedBall 0 r)) (hM : ∀ x ∈ closedBall 0 r, ‖F x‖ ≤ M)
    (x : σ → ℂ) (hx : ‖x‖ < r) : ‖F x - F 0‖ ≤ 2 * M * ‖x‖ / r := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hmem : ∀ t : ℂ, t ∈ ball (0 : ℂ) (r / ‖x‖) → t • x ∈ closedBall (0 : σ → ℂ) r := by
    intro t ht
    rw [mem_ball_zero_iff, lt_div_iff₀ hxp] at ht
    rw [mem_closedBall_zero_iff, norm_smul]; exact ht.le
  have hgd : DifferentiableOn ℂ (fun t : ℂ => F (t • x)) (ball 0 (r / ‖x‖)) := fun t ht =>
    ((hF _ (hmem t ht)).differentiableAt.comp t
      (differentiableAt_id.smul_const x)).differentiableWithinAt
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (r / ‖x‖) := mem_ball_self (div_pos (hxp.trans hx) hxp)
  have hmap : Set.MapsTo (fun t : ℂ => F (t • x)) (ball 0 (r / ‖x‖))
      (closedBall (F ((0 : ℂ) • x)) (2 * M)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hM _ (hmem t ht)
    have h2 := hM _ (hmem 0 h0)
    calc ‖F (t • x) - F ((0 : ℂ) • x)‖ ≤ ‖F (t • x)‖ + ‖F ((0 : ℂ) • x)‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add h1 h2
      _ = 2 * M := by ring
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) (r / ‖x‖) := by
    rw [mem_ball_zero_iff, norm_one, one_lt_div hxp]; exact hx
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hmap h1
  rw [one_smul, zero_smul, dist_eq_norm, dist_zero_right, norm_one, mul_one,
    div_div_eq_mul_div] at this
  exact this

theorem cauchyEstimateWithInverses_holds : CauchyEstimateWithInverses := by
  intro σ _ _ F r M hr hF hM d
  have hM' : ∀ z : σ → ℂ, ‖z‖ ≤ r → ‖F z‖ ≤ M := fun z hz => hM z (mem_closedBall_zero_iff.2 hz)
  refine ⟨norm_taylorCoeff_le₃ hr hF hM' d, fun h0 => ?_⟩
  have ha0 : 0 < ‖F 0‖ := norm_pos_iff.2 h0
  have haM : ‖F 0‖ ≤ M := hM' 0 (by simp [hr.le])
  have hM0 : 0 < M := ha0.trans_le haM
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r * ‖F 0‖ / (2 * 2 * M) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρr : ρ < r := by
    rw [hρ, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hr hM0, mul_le_mul_of_nonneg_left haM hr.le]
  have hlow : ∀ z : σ → ℂ, ‖z‖ ≤ ρ → ‖F 0‖ / 2 ≤ ‖F z‖ := by
    intro z hz
    have h1 := schwarz_norm_sub_le_of_bounded hF hM z (hz.trans_lt hρr)
    have h2 : 2 * M * ‖z‖ / r ≤ ‖F 0‖ / 2 := by
      rw [div_le_iff₀ hr]
      have e1 : 2 * M * ‖z‖ ≤ 2 * M * ρ := by gcongr
      have e2 : 2 * M * ρ = ‖F 0‖ / 2 * r := by rw [hρ]; field_simp
      linarith
    have h3 := norm_sub_norm_le (F 0) (F z)
    rw [norm_sub_rev] at h3
    linarith
  have hne : ∀ z : σ → ℂ, ‖z‖ ≤ ρ → F z ≠ 0 := fun z hz h => by
    have := hlow z hz; rw [h, norm_zero] at this; linarith
  have hGa : AnalyticOnNhd ℂ (fun z => (F z)⁻¹) (closedBall 0 ρ) := fun z hz =>
    (hF z (mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans hρr.le))).inv
      (hne z (mem_closedBall_zero_iff.1 hz))
  have hGb : ∀ z : σ → ℂ, ‖z‖ ≤ ρ → ‖(F z)⁻¹‖ ≤ 2 / ‖F 0‖ := by
    intro z hz
    rw [norm_inv]
    calc ‖F z‖⁻¹ ≤ (‖F 0‖ / 2)⁻¹ := inv_anti₀ (by positivity) (hlow z hz)
      _ = 2 / ‖F 0‖ := by rw [inv_div]
  have hb := norm_taylorCoeff_le₃ hρ0 hGa hGb d
  have hA0 : AnalyticAt ℂ F 0 := hF 0 (by simp [hr.le])
  have hB0 : AnalyticAt ℂ (fun z => (F z)⁻¹) 0 := hGa 0 (by simp [hρ0.le])
  have hinv : tc (fun z => (F z)⁻¹) = (tc F)⁻¹ := by
    rw [MvPowerSeries.eq_inv_iff_mul_eq_one (by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, taylorCoeff_zero₄]; exact h0)]
    rw [← taylorSeries_mul₄ hB0 hA0]
    refine (taylorSeries_congr₂ ?_).trans taylorSeries_one_eq_one
    filter_upwards [hA0.continuousAt.eventually_ne h0] with z hz
    exact inv_mul_cancel₀ hz
  rw [hinv] at hb
  refine hb.trans ?_
  rw [div_eq_mul_inv (2 / ‖F 0‖), ← inv_pow, hρ, inv_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  nlinarith

end MumfordTateTateForms.LG
