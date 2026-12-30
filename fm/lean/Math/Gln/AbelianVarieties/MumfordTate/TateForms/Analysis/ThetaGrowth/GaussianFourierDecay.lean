import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ThetaGrowth.FourierContourShift

open Complex

namespace MumfordTateTateForms.LG

section lmP16

open MeasureTheory Set UnitAddTorus

theorem norm_star_pi {n : ℕ} (v : Fin n → ℂ) : ‖star v‖ = ‖v‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [Pi.star_apply, norm_star]; exact norm_le_pi_norm v i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
      rw [← norm_star (v i)]; exact norm_le_pi_norm (star v) i

theorem star_update_eq_update_star {n k : ℕ} [DecidableEq (Fin k)] (v : Fin k → Fin n → ℂ) (i : Fin k)
    (z : Fin n → ℂ) :
    (fun j => star (Function.update v i z j)) = Function.update (fun j => star (v j)) i (star z) := by
  funext j
  exact Function.apply_update (fun _ => star) v i z j

noncomputable def conjMultilinearMap {n k : ℕ} (f : ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin n → ℂ) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin n → ℂ) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v => star (f fun i => star (v i))
      map_update_add' := fun v i x y => by
        simp only [star_update_eq_update_star, star_add, f.map_update_add]
      map_update_smul' := fun v i c x => by
        simp only [star_update_eq_update_star, star_smul, f.map_update_smul, star_star] }
    ‖f‖ fun v => by
      show ‖star (f fun i => star (v i))‖ ≤ _
      rw [norm_star]
      refine (f.le_opNorm _).trans (le_of_eq ?_)
      simp only [norm_star_pi]

noncomputable def conjMultilinearSeries {n : ℕ} (p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ) :
    FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ := fun k => conjMultilinearMap (p k)

theorem radius_le_radius_conjMultilinearSeries {n : ℕ} (p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ) :
    p.radius ≤ (conjMultilinearSeries p).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr
  refine (conjMultilinearSeries p).le_radius_of_bound C fun k => le_trans ?_ (hC k)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  unfold conjMultilinearSeries conjMultilinearMap
  exact MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

noncomputable def periodicTorusMap {n : ℕ} (F : (Fin n → ℂ) → ℂ) (hF : Continuous F)
    (hper : ∀ x (l : Fin n → ℤ), F (x + zc l) = F x) : C(UnitAddTorus (Fin n), ℂ) :=
  ⟨torusFunctionOfRepresentatives F, continuous_torusFunctionOfRepresentatives F hF hper⟩

theorem mFourierCoeff_periodicTorusMap {n : ℕ} (F : (Fin n → ℂ) → ℂ) (hF : Continuous F)
    (hper : ∀ x (l : Fin n → ℤ), F (x + zc l) = F x) (m : Fin n → ℤ) :
    mFourierCoeff (periodicTorusMap F hF hper) m =
      ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}, bFourPhi (-m) F (rc x) := by
  rw [mFourierCoeff_eq_integral _ m 0]
  simp only [Pi.zero_apply, zero_add]
  congr 1
  funext x
  rw [smul_eq_mul, bFour_mFourier]
  show ee _ * torusFunctionOfRepresentatives F _ = _
  rw [torusFunctionOfRepresentatives_coe F hper x, character_mul_eq_fourier_integrand]

theorem exists_norm_le_of_periodic_of_abs_im_le {n : ℕ} (Φ : (Fin n → ℂ) → ℂ) (hΦ : Continuous Φ)
    (hper : ∀ x (l : Fin n → ℤ), Φ (x + zc l) = Φ x) (R : ℝ) :
    ∃ M, ∀ v : Fin n → ℂ, (∀ i, |(v i).im| ≤ R) → ‖Φ v‖ ≤ M := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin n => (Icc (0:ℝ) 1 ×ℂ Icc (-R) R)) :=
    isCompact_univ_pi fun _ => isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
  refine ⟨M, fun v hv => ?_⟩
  have h1 := hper (v - zc fun i => ⌊(v i).re⌋) fun i => ⌊(v i).re⌋
  rw [sub_add_cancel] at h1
  rw [h1]
  refine hM _ (Set.mem_univ_pi.2 fun i => ?_)
  have hre : ((v - zc fun i => ⌊(v i).re⌋) i).re = Int.fract (v i).re := by
    simp only [zc, Pi.sub_apply, Complex.sub_re, Complex.intCast_re, Int.self_sub_floor]
  have him : ((v - zc fun i => ⌊(v i).re⌋) i).im = (v i).im := by
    simp only [zc, Pi.sub_apply, Complex.sub_im, Complex.intCast_im, sub_zero]
  refine ⟨?_, ?_⟩
  · show ((v - zc fun i => ⌊(v i).re⌋) i).re ∈ Icc (0:ℝ) 1
    rw [hre]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · show ((v - zc fun i => ⌊(v i).re⌋) i).im ∈ Icc (-R) R
    rw [him]; exact abs_le.1 (hv i)

theorem integral_unitCube_shift_single {n : ℕ} (Φ : (Fin n → ℂ) → ℂ) (hΦ : Differentiable ℂ Φ)
    (hper : ∀ x (l : Fin n → ℤ), Φ (x + zc l) = Φ x) (k : Fin n) (s : ℝ) :
    ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}, Φ (rc x + ((s : ℂ) * I) • Pi.single k (1:ℂ)) =
      ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}, Φ (rc x) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by have := k.pos; omega⟩
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic_of_abs_im_le Φ hΦ.continuous hper |s|
  set ek : Fin (d + 1) → ℂ := Pi.single k (1:ℂ) with hek
  have hS : {x : Fin (d + 1) → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1} = univ.pi fun _ => Ioc (0:ℝ) 1 := by
    ext; simp
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  have hrc : Continuous fun x : Fin (d + 1) → ℝ => rc x :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hc1 : Continuous fun x : Fin (d + 1) → ℝ => Φ (rc x + ((s : ℂ) * I) • ek) :=
    hΦ.continuous.comp (hrc.add continuous_const)
  have hc0 : Continuous fun x : Fin (d + 1) → ℝ => Φ (rc x) := hΦ.continuous.comp hrc
  have him1 : ∀ x : Fin (d + 1) → ℝ, ∀ i, |((rc x + ((s : ℂ) * I) • ek) i).im| ≤ |s| := by
    intro x i
    by_cases hi : i = k
    · subst hi; simp [rc, hek]
    · simp [rc, hek, Pi.single_apply, hi]
  have him0 : ∀ x : Fin (d + 1) → ℝ, ∀ i, |((rc x) i).im| ≤ |s| := by
    intro x i; simp [rc]
  rw [hS, volume_pi, Measure.restrict_pi_pi]
  have hmp := MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)) k)
  rw [← hmp.integral_comp', ← hmp.integral_comp']
  rw [integral_prod_symm]
  swap
  · first
    | exact Integrable.of_bound ((hc1.measurable.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable) M
        (Filter.Eventually.of_forall fun p => hM _ (him1 _))
    | exact Integrable.of_bound ((hc0.measurable.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable) M
        (Filter.Eventually.of_forall fun p => hM _ (him0 _))
  rw [integral_prod_symm]
  swap
  · first
    | exact Integrable.of_bound ((hc1.measurable.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable) M
        (Filter.Eventually.of_forall fun p => hM _ (him1 _))
    | exact Integrable.of_bound ((hc0.measurable.comp (MeasurableEquiv.measurable _)).aestronglyMeasurable) M
        (Filter.Eventually.of_forall fun p => hM _ (him0 _))
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  set w : Fin (d + 1) → ℂ := rc (Fin.insertNth k (0:ℝ) y) with hw
  have hins : ∀ t : ℝ, rc ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm (t, y)) =
      w + (t : ℂ) • ek := by
    intro t
    funext i
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
    · simp [hw, hek, rc]
    · simp [hw, hek, rc, Pi.single_apply, Fin.succAbove_ne]
  simp_rw [hins]
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : Differentiable ℂ fun z : ℂ => Φ (w + z • ek) := by fun_prop
  have hp : ∀ z : ℂ, (fun z : ℂ => Φ (w + z • ek)) (z + 1) = (fun z : ℂ => Φ (w + z • ek)) z := by
    intro z
    have hz : ek = zc (Pi.single k (1:ℤ)) := by
      funext i
      simp only [hek, zc, Pi.single_apply]
      split_ifs <;> simp
    show Φ (w + (z + 1) • ek) = Φ (w + z • ek)
    rw [add_smul, one_smul, ← add_assoc, hz, hper]
  have h := bFour_rect (fun z => Φ (w + z • ek)) hd hp s
  have e : ∀ t : ℝ, w + ((t : ℂ) + s * I) • ek = w + (t : ℂ) • ek + ((s : ℂ) * I) • ek :=
    fun t => by rw [add_smul, add_assoc]
  simp only [e] at h
  exact h.symm

theorem integral_unitCube_shift {n : ℕ} (Φ : (Fin n → ℂ) → ℂ) (hΦ : Differentiable ℂ Φ)
    (hper : ∀ x (l : Fin n → ℤ), Φ (x + zc l) = Φ x) (y : Fin n → ℝ) :
    ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}, Φ (rc x + fun i => (y i : ℂ) * I) =
      ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}, Φ (rc x) := by
  classical
  suffices h : ∀ S : Finset (Fin n), ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1},
      Φ (rc x + fun i => if i ∈ S then (y i : ℂ) * I else 0) =
        ∫ x in {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}, Φ (rc x) by
    simpa using h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    congr 1; funext x; congr 1; funext i; simp
  | @insert k S hk ih =>
    have h1 := integral_unitCube_shift_single (fun v => Φ (v + fun i => if i ∈ S then (y i : ℂ) * I else 0))
      (hΦ.comp (differentiable_id.add (differentiable_const _)))
      (fun x l => by first | (dsimp only; rw [add_right_comm, hper]) | rw [add_right_comm, hper]) k (y k)
    try simp only at h1
    rw [← ih, ← h1]
    congr 1; funext x; congr 1; funext i
    by_cases hik : i = k
    · subst hik; simp [hk]
    · simp [hik, Pi.single_apply]

theorem norm_mFourierCoeff_le_gaussian {n : ℕ} (C : ℝ) (F : (Fin n → ℂ) → ℂ) (B : ℝ) (hF : Differentiable ℂ F)
    (hper : ∀ x (l : Fin n → ℤ), F (x + zc l) = F x)
    (hB : ∀ x, ‖F x‖ ≤ B * Real.exp (C * ‖x‖ ^ 2)) (m : Fin n → ℤ) :
    ‖mFourierCoeff (periodicTorusMap F hF.continuous hper) m‖ ≤
      B * Real.exp (2 * max C 0) * Real.exp (-(1 / (max C 0 + 1)) * ∑ i, (m i : ℝ) ^ 2) := by
  set D := max C 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  set t := 1 / (D + 1) with ht
  have ht0 : 0 < t := by rw [ht]; exact div_pos one_pos (by linarith)
  have htD : D * t ≤ 1 := by
    rw [ht, mul_one_div, div_le_one (by linarith)]; linarith
  have hB0 : 0 ≤ B := by
    have h0 := (norm_nonneg _).trans (hB 0)
    simpa using h0
  set S := ∑ i, (m i : ℝ) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [mFourierCoeff_periodicTorusMap, ← integral_unitCube_shift (bFourPhi (-m) F) (bFourPhi_diff _ F hF) (bFourPhi_per _ F hper)
    (fun i => -(t * m i))]
  have hS' : {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1} = univ.pi fun _ => Ioc (0:ℝ) 1 := by
    ext; simp
  have hvol : (volume : Measure (Fin n → ℝ)) {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1} = 1 := by
    rw [hS']; simp [volume_pi, Measure.pi_pi, Real.volume_Ioc]
  have key : 0 ≤ 2 * Real.pi - 2 * (D * t) - 1 := by nlinarith [Real.pi_gt_three]
  have hpt : ∀ x ∈ {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1},
      ‖bFourPhi (-m) F (rc x + fun i => ((-(t * m i) : ℝ) : ℂ) * I)‖ ≤
        B * Real.exp (2 * D) * Real.exp (-t * S) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    set v : Fin n → ℂ := rc x + fun i => ((-(t * m i) : ℝ) : ℂ) * I with hv
    have hre : ∀ i, (v i).re = x i := by intro i; simp [hv, rc]
    have him : ∀ i, (v i).im = -(t * m i) := by intro i; simp [hv, rc]
    rw [bFourPhi_norm]
    have hsum : ∑ i, (((-m) i : ℤ) : ℝ) * (v i).im = t * S := by
      simp only [him, hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.neg_apply, Int.cast_neg]; ring
    rw [hsum]
    have hnv : ‖v‖ ^ 2 ≤ 2 + 2 * t ^ 2 * S := by
      have hr : ‖v‖ ≤ Real.sqrt (2 + 2 * t ^ 2 * S) := by
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        rw [hre, him]
        apply Real.le_sqrt_of_sq_le
        have hmi : (m i : ℝ) ^ 2 ≤ S :=
          Finset.single_le_sum (f := fun i => (m i : ℝ) ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ i)
        have h1 : |x i| ≤ 1 := by rw [abs_of_pos (hx i).1]; exact (hx i).2
        have h2 : |-(t * (m i : ℝ))| ^ 2 = t ^ 2 * (m i : ℝ) ^ 2 := by rw [sq_abs]; ring
        have h3 : t ^ 2 * (m i : ℝ) ^ 2 ≤ t ^ 2 * S := mul_le_mul_of_nonneg_left hmi (sq_nonneg t)
        nlinarith [abs_nonneg (x i), abs_nonneg (-(t * (m i : ℝ))),
          sq_nonneg (|x i| - |-(t * (m i : ℝ))|)]
      calc ‖v‖ ^ 2 ≤ (Real.sqrt (2 + 2 * t ^ 2 * S)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
        _ = 2 + 2 * t ^ 2 * S := Real.sq_sqrt (by positivity)
    calc Real.exp (-(2 * Real.pi * (t * S))) * ‖F v‖
        ≤ Real.exp (-(2 * Real.pi * (t * S))) * (B * Real.exp (D * (2 + 2 * t ^ 2 * S))) := by
          refine mul_le_mul_of_nonneg_left ((hB v).trans ?_) (Real.exp_pos _).le
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB0
          calc C * ‖v‖ ^ 2 ≤ D * ‖v‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
            _ ≤ D * (2 + 2 * t ^ 2 * S) := mul_le_mul_of_nonneg_left hnv hD0
      _ = B * Real.exp (2 * D) * Real.exp (-(2 * Real.pi * (t * S)) + 2 * D * t ^ 2 * S) := by
          rw [show D * (2 + 2 * t ^ 2 * S) = 2 * D + 2 * D * t ^ 2 * S by ring, Real.exp_add,
            Real.exp_add]
          ring
      _ ≤ B * Real.exp (2 * D) * Real.exp (-t * S) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
            (mul_nonneg hB0 (Real.exp_pos _).le)
          nlinarith [mul_nonneg (mul_nonneg hS0 ht0.le) key]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (s := {x : Fin n → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1})
    (C := B * Real.exp (2 * D) * Real.exp (-t * S)) (by rw [hvol]; simp) hpt
  simp only [Measure.real, hvol, ENNReal.toReal_one, mul_one] at this
  exact this

theorem hasSum_fourier_of_periodic_differentiable {n : ℕ} (F : (Fin n → ℂ) → ℂ) (hF : Differentiable ℂ F)
    (hper : ∀ x (l : Fin n → ℤ), F (x + zc l) = F x) (K c : ℝ) (hc : 0 < c)
    (hbd : ∀ m, ‖mFourierCoeff (periodicTorusMap F hF.continuous hper) m‖ ≤
      K * Real.exp (-c * ∑ i, (m i : ℝ) ^ 2))
    (x : Fin n → ℂ) :
    HasSum (fun m => mFourierCoeff (periodicTorusMap F hF.continuous hper) m *
      exp (2 * Real.pi * I * ∑ i, (m i : ℂ) * x i)) (F x) := by
  obtain ⟨u, y, rfl⟩ : ∃ u y : Fin n → ℝ, x = rc u + fun i => (y i : ℂ) * I :=
    ⟨fun i => (x i).re, fun i => (x i).im, by funext i; simp [rc, Complex.re_add_im]⟩
  set H : (Fin n → ℂ) → ℂ := fun v => F (v + fun i => (y i : ℂ) * I) with hHdef
  have hH : Differentiable ℂ H := hF.comp (differentiable_id.add (differentiable_const _))
  have hperH : ∀ v (l : Fin n → ℤ), H (v + zc l) = H v := fun v l => by
    simp only [hHdef]; rw [add_right_comm, hper]
  have hcoefH : ∀ m, mFourierCoeff (periodicTorusMap H hH.continuous hperH) m =
      Complex.exp (2 * Real.pi * I * ∑ i, (m i : ℂ) * ((y i : ℂ) * I)) *
        mFourierCoeff (periodicTorusMap F hF.continuous hper) m := by
    intro m
    rw [mFourierCoeff_periodicTorusMap, mFourierCoeff_periodicTorusMap, ← integral_unitCube_shift (bFourPhi (-m) F) (bFourPhi_diff _ F hF)
      (bFourPhi_per _ F hper) y, ← integral_const_mul]
    congr 1; funext z
    simp only [bFourPhi, hHdef]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [Pi.add_apply, Pi.neg_apply, Int.cast_neg, mul_add, Finset.sum_add_distrib,
      neg_mul, Finset.sum_neg_distrib]
    ring
  have hK : 0 ≤ K := (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((norm_nonneg _).trans (hbd 0))
  set K0 := ∑ i, (2 * Real.pi * |y i| + 1) ^ 2 / (4 * c) with hK0
  have hsum : Summable (mFourierCoeff (periodicTorusMap H hH.continuous hperH)) := by
    refine Summable.of_norm_bounded
      ((bFour_summable (d := n) (c := 1) one_pos).mul_left (K * Real.exp K0)) fun m => ?_
    rw [hcoefH, norm_mul]
    have hey : ‖Complex.exp (2 * Real.pi * I * ∑ i, (m i : ℂ) * ((y i : ℂ) * I))‖ =
        Real.exp (-(2 * Real.pi * ∑ i, (m i : ℝ) * y i)) := by
      have e := bFourPhi_norm m (fun _ => (1:ℂ)) (fun i => (y i : ℂ) * I)
      simp only [bFourPhi, mul_one, norm_one] at e
      rw [e]
      congr 3
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hper_i : ∀ i, -(2 * Real.pi * ((m i : ℝ) * y i)) - c * (m i : ℝ) ^ 2 ≤
        (2 * Real.pi * |y i| + 1) ^ 2 / (4 * c) - |(m i : ℝ)| := by
      intro i
      have hA : -(2 * Real.pi * ((m i : ℝ) * y i)) ≤ 2 * Real.pi * |y i| * |(m i : ℝ)| := by
        have := neg_abs_le ((m i : ℝ) * y i)
        rw [abs_mul] at this
        nlinarith [Real.pi_pos]
      have hq : (2 * Real.pi * |y i| + 1) * |(m i : ℝ)| - c * |(m i : ℝ)| ^ 2 ≤
          (2 * Real.pi * |y i| + 1) ^ 2 / (4 * c) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [sq_nonneg (2 * c * |(m i : ℝ)| - (2 * Real.pi * |y i| + 1))]
      have : |(m i : ℝ)| ^ 2 = (m i : ℝ) ^ 2 := sq_abs _
      nlinarith
    have hall := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper_i i
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hK0] at hall
    rw [hey]
    calc Real.exp (-(2 * Real.pi * ∑ i, (m i : ℝ) * y i)) *
          ‖mFourierCoeff (periodicTorusMap F hF.continuous hper) m‖
        ≤ Real.exp (-(2 * Real.pi * ∑ i, (m i : ℝ) * y i)) *
            (K * Real.exp (-c * ∑ i, (m i : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbd m) (Real.exp_pos _).le
      _ = K * Real.exp (-(2 * Real.pi * ∑ i, (m i : ℝ) * y i) + -c * ∑ i, (m i : ℝ) ^ 2) := by
          rw [Real.exp_add]; ring
      _ ≤ K * Real.exp (K0 + -1 * ∑ i, |(m i : ℝ)|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hK
      _ = K * Real.exp K0 * Real.exp (-1 * ∑ i, |(m i : ℝ)|) := by rw [Real.exp_add]; ring
  have h := hasSum_mFourier_series_apply_of_summable hsum (fun i => (u i : UnitAddCircle))
  simp only [smul_eq_mul, bFour_mFourier] at h
  have hG : (periodicTorusMap H hH.continuous hperH) (fun i => (u i : UnitAddCircle)) =
      F (rc u + fun i => (y i : ℂ) * I) := by
    show torusFunctionOfRepresentatives H _ = _
    rw [torusFunctionOfRepresentatives_coe H hperH u]
  rw [hG] at h
  convert h using 1
  funext m
  rw [hcoefH]
  unfold ee
  rw [mul_comm (Complex.exp _) (mFourierCoeff _ m), mul_assoc (mFourierCoeff _ m), ← Complex.exp_add]
  congr 2
  simp only [Pi.add_apply, rc, mul_add, Finset.sum_add_distrib]
  push_cast
  ring

end lmP16

theorem gauss_four (n : ℕ) (C : ℝ) : ∃ c C' : ℝ, 0 < c ∧ 0 ≤ C' ∧ ∀ (F : (Fin n → ℂ) → ℂ) (B : ℝ), Differentiable ℂ F →
    (∀ (l : Fin n → ℤ) x, F (x + zc l) = F x) → (∀ x, ‖F x‖ ≤ B * Real.exp (C * ‖x‖ ^ 2)) →
    ∃ a : (Fin n → ℤ) → ℂ, (∀ m, ‖a m‖ ≤ B * Real.exp C' * Real.exp (-c * ∑ i, (m i : ℝ) ^ 2)) ∧
      ∀ x : Fin n → ℂ, HasSum (fun m => a m * exp (2 * Real.pi * I * ∑ i, (m i : ℂ) * x i)) (F x) := by
  have hD0 : 0 ≤ max C 0 := le_max_right _ _
  have hc : 0 < 1 / (max C 0 + 1) := div_pos one_pos (by linarith)
  refine ⟨1 / (max C 0 + 1), 2 * max C 0, hc, by linarith, fun F B hF hper hB => ?_⟩
  have hper' : ∀ x (l : Fin n → ℤ), F (x + zc l) = F x := fun x l => hper l x
  have hbd := norm_mFourierCoeff_le_gaussian C F B hF hper' hB
  exact ⟨UnitAddTorus.mFourierCoeff (periodicTorusMap F hF.continuous hper'), hbd,
    hasSum_fourier_of_periodic_differentiable F hF hper' (B * Real.exp (2 * max C 0)) (1 / (max C 0 + 1)) hc hbd⟩

theorem analytic_conj {n : ℕ} {F : (Fin n → ℂ) → ℂ} (h : AnalyticOnNhd ℂ F Set.univ) :
    AnalyticOnNhd ℂ (fun x => (starRingEnd ℂ) (F (star x))) Set.univ := by
  intro x _
  obtain ⟨p, r, hp⟩ := h (star x) trivial
  refine ⟨conjMultilinearSeries p, r, hp.r_le.trans (radius_le_radius_conjMultilinearSeries p), hp.r_pos, fun {y} hy => ?_⟩
  have hy' : star y ∈ Metric.eball (0 : Fin n → ℂ) r := by
    have e : edist (star y) 0 = edist y 0 := by
      rw [edist_dist, edist_dist, dist_zero_right, dist_zero_right, norm_star_pi]
    rw [Metric.mem_eball] at hy ⊢
    rwa [e]
  have h2 := (hp.hasSum hy').star
  show HasSum (fun k => star (p k fun _ => star y)) (starRingEnd ℂ (F (star (x + y))))
  rw [starRingEnd_apply, star_add]
  exact h2

end MumfordTateTateForms.LG
