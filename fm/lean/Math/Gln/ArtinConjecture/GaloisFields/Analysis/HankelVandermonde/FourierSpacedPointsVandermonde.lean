import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate ContDiff FourierTransform SchwartzMap
noncomputable section
namespace ArtinGaloisProofs.A6Four

theorem hasSum_schwartz (f : 𝓢(ℝ, ℂ)) (x : ℝ) (h : ∀ m : ℤ, m ≠ 0 → f (x + m) = 0) :
    HasSum (fun k : ℤ => 𝓕 (f : ℝ → ℂ) k * fourier k (x : UnitAddCircle)) (f x) := by
  have hsum : Summable (fun k : ℤ => 𝓕 (f : ℝ → ℂ) k) := by
    have h1 := ((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
    exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) h1
  have hs : Summable (fun k : ℤ => 𝓕 (f : ℝ → ℂ) k * fourier k (x : UnitAddCircle)) := by
    refine Summable.of_norm_bounded hsum.norm fun k => ?_
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  convert hs.hasSum using 1
  have := f.tsum_eq_tsum_fourier x
  rw [tsum_eq_single 0 h] at this
  simpa [SchwartzMap.fourier_coe] using this

theorem grid : ArtinGalois.A9.Grid := by
  intro n η hn hη hsupp ν hν
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (0 : ℝ) < 2 * Real.pi * n := by positivity
  have hout : ∀ y : ℝ, Real.pi * n ≤ |y| → η y = 0 := by
    intro y hy
    by_contra h0
    have h2 := hsupp (subset_tsupport η h0)
    have : |y| < Real.pi * n := abs_lt.2 ⟨by linarith [h2.1], h2.2⟩
    linarith
  let g : ℝ → ℂ := fun y => η (2 * Real.pi * n * y)
  have hg : HasCompactSupport g := by
    apply HasCompactSupport.intro (K := Set.Icc (-1) 1) isCompact_Icc
    intro y hy
    apply hout
    rw [abs_mul, abs_of_pos hc]
    have : 1 < |y| := by
      by_contra h1
      exact hy (abs_le.1 (not_lt.1 h1))
    have hp : 0 ≤ Real.pi * n := by positivity
    nlinarith
  have hgs : ContDiff ℝ ∞ g := hη.comp (contDiff_const.mul contDiff_id)
  let f := hg.toSchwartzMap hgs
  have hf : ∀ y, f y = η (2 * Real.pi * n * y) := fun y => rfl
  have key := hasSum_schwartz f (ν / (2 * Real.pi * n)) (by
    intro m hm
    rw [hf]
    apply hout
    have e : 2 * Real.pi * n * (ν / (2 * Real.pi * n) + m) = ν + 2 * Real.pi * n * m := by
      field_simp
    rw [e]
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
    have h3 : 2 * Real.pi * n ≤ |2 * Real.pi * n * m| := by
      rw [abs_mul, abs_of_pos hc]
      nlinarith
    have h4 := abs_sub_abs_le_abs_sub (2 * Real.pi * n * (m : ℝ)) (-ν)
    rw [abs_neg, sub_neg_eq_add, add_comm _ ν] at h4
    linarith)
  have hν' : 2 * Real.pi * n * (ν / (2 * Real.pi * n)) = ν := by field_simp
  rw [hf, hν'] at key
  have key' := (Equiv.neg ℤ).hasSum_iff.2 key
  refine key'.congr_fun fun k => ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  have eF : 𝓕 (f : ℝ → ℂ) ((-k : ℤ) : ℝ) = ArtinGalois.AW.hat η (k / n * I) / (2 * Real.pi * n) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul, hf]
    unfold ArtinGalois.AW.hat
    have hi := Measure.integral_comp_mul_left
      (fun v : ℝ => η v * Complex.exp ((k : ℂ) / n * I * v)) (2 * Real.pi * n)
    rw [abs_inv, abs_of_pos hc, Complex.real_smul] at hi
    rw [show (∫ v : ℝ, η v * Complex.exp ((k : ℂ) / n * I * v)) / (2 * Real.pi * n) =
      ((2 * Real.pi * n)⁻¹ : ℝ) * ∫ v : ℝ, η v * Complex.exp ((k : ℂ) / n * I * v) by
        push_cast; ring, ← hi]
    congr 1
    funext v
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
    rw [mul_comm]
    congr 2
    push_cast
    field_simp
  rw [eF, fourier_coe_apply]
  congr 2
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hp0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem unit_interval {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (c : ℝ) :
    ‖f c‖ ^ 2 ≤ ∫ t in (c - 1 / 2)..(c + 1 / 2), (2 * ‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2) := by
  have hd : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hfc := hf.continuous
  let g' : ℝ → ℝ := fun t => 2 * inner ℝ (f t) (deriv f t)
  let h : ℝ → ℝ := fun t => ‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2
  have hg : ∀ t, HasDerivAt (fun s => ‖f s‖ ^ 2) (g' t) t := fun t =>
    ((hf.differentiable one_ne_zero) t).hasDerivAt.norm_sq
  have hg'c : Continuous g' := continuous_const.mul (hfc.inner hd)
  have hhc : Continuous h := (hfc.norm.pow 2).add (hd.norm.pow 2)
  have hb : ∀ t, |g' t| ≤ h t := by
    intro t
    have h1 := abs_real_inner_le_norm (f t) (deriv f t)
    have h2 := sq_nonneg (‖f t‖ - ‖deriv f t‖)
    rw [abs_mul, abs_two]
    simp only [h]
    nlinarith
  set H := ∫ t in (c - 1 / 2)..(c + 1 / 2), h t with hH
  have hstep : ∀ s ∈ Set.Icc (c - 1 / 2) (c + 1 / 2), ‖f c‖ ^ 2 - H ≤ ‖f s‖ ^ 2 := by
    intro s hs
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := c)
      (fun t _ => hg t) (hg'c.intervalIntegrable _ _)
    have hb1 : |∫ t in s..c, g' t| ≤ H := by
      rcases le_total s c with hsc | hcs
      · refine (intervalIntegral.abs_integral_le_integral_abs hsc).trans ?_
        refine (intervalIntegral.integral_mono_on hsc (hg'c.abs.intervalIntegrable _ _)
          (hhc.intervalIntegrable _ _) fun t _ => hb t).trans ?_
        exact intervalIntegral.integral_mono_interval hs.1 hsc (by linarith)
          (Eventually.of_forall fun t => by positivity) (hhc.intervalIntegrable _ _)
      · rw [intervalIntegral.integral_symm, abs_neg]
        refine (intervalIntegral.abs_integral_le_integral_abs hcs).trans ?_
        refine (intervalIntegral.integral_mono_on hcs (hg'c.abs.intervalIntegrable _ _)
          (hhc.intervalIntegrable _ _) fun t _ => hb t).trans ?_
        exact intervalIntegral.integral_mono_interval (by linarith) hcs hs.2
          (Eventually.of_forall fun t => by positivity) (hhc.intervalIntegrable _ _)
    have := (abs_le.1 hb1).2
    linarith
  have hint : Continuous fun t => ‖f t‖ ^ 2 := hfc.norm.pow 2
  have h1 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : c - 1 / 2 ≤ c + 1 / 2)
    (continuous_const.intervalIntegrable _ _) (hint.intervalIntegrable _ _) hstep
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : (∫ t in (c - 1 / 2)..(c + 1 / 2), (2 * ‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2)) =
      (∫ t in (c - 1 / 2)..(c + 1 / 2), ‖f t‖ ^ 2) + H := by
    rw [hH, ← intervalIntegral.integral_add (hint.intervalIntegrable _ _)
      (hhc.intervalIntegrable _ _)]
    congr 1
    funext t
    simp only [h]
    ring
  rw [h2]
  linarith

theorem spaced : ArtinGalois.A9.Spaced := by
  intro f θ a b hab hf
  have hc : Continuous fun t => 2 * ‖f t‖ ^ 2 + ‖deriv f t‖ ^ 2 :=
    ((hf.continuous.norm.pow 2).const_mul 2).add ((hf.continuous_deriv le_rfl).norm.pow 2)
  induction b, hab using Int.leInduction with
  | base => simpa using unit_interval hf (a + θ)
  | succ b hab ih =>
    have e : Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1 := unit_interval hf (((b + 1 : ℤ) : ℝ) + θ)
    have el : ((b + 1 : ℤ) : ℝ) + θ - 1 / 2 = b + θ + 1 / 2 := by push_cast; ring
    rw [el] at h1
    rw [e, Finset.sum_insert (by simp), ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ (b + θ + 1 / 2)) (hc.intervalIntegrable _ _)]
    linarith

theorem spacedPoints_vandermonde : ArtinGalois.A9.Vdm := by
  intro h p x hp
  let q : Fin h → ℂ[X] := fun b =>
    if (b : ℕ) < p.natDegree then X ^ (b : ℕ) else X ^ ((b : ℕ) - p.natDegree) * p
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x q ?_ ?_]
  · congr 1
    ext a b
    simp only [Matrix.of_apply, q]
    split_ifs <;> simp
  · intro b
    simp only [q]
    split_ifs with hb
    · exact natDegree_X_pow _
    · rw [Monic.natDegree_mul (monic_X_pow _) hp, natDegree_X_pow]
      omega
  · intro b
    simp only [q]
    split_ifs with hb
    · exact monic_X_pow _
    · exact (monic_X_pow _).mul hp

end ArtinGaloisProofs.A6Four

theorem ArtinGalois.MeanValueTheory.grid_holds : ArtinGalois.MeanValueTheory.Grid := ArtinGaloisProofs.A6Four.grid
theorem ArtinGalois.MeanValueTheory.spaced_holds : ArtinGalois.MeanValueTheory.Spaced := ArtinGaloisProofs.A6Four.spaced
theorem ArtinGalois.MeanValueTheory.vandermonde_det_holds : ArtinGalois.MeanValueTheory.Vdm := ArtinGaloisProofs.A6Four.spacedPoints_vandermonde
