import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Zeros
import Gln.GaussianModel.FiniteCovers.Cells.LinearFlows
import Gln.GaussianModel.FiniteCovers.Diffusion.Defs

open Complex MeasureTheory Set
open GaussianFoundations GaussianFoundations.Zeros
open GeneralLinearForms.B.zeros
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂.Cross
variable {Z : Flow}

theorem exists_descent {χ : Z → ℂ} (h : χ ∈ Irr Z) : ∃ (Y : Flow) (_ : FiniteCoverTheory.Linear Y) (q : Z.Hom Y), ∃ χ' ∈ Irr Y, ∀ z, χ' (q z) = χ z := by
  obtain ⟨σ, irr, rfl⟩ := h
  obtain ⟨Y, l, q, k⟩ := FiniteCoverTheory.exists_linear (Z := Z) ⟨σ.hom.codRestrict _ σ.mem_unitary, σ.continuous.subtype_mk _⟩ fun t => Subtype.ext (σ.real t)
  let π := (Submonoid.subtype _).comp (q.toMonoidHom.liftOfSurjective q.surjective' ⟨σ.hom.codRestrict _ σ.mem_unitary, fun z e => ((k z).1 e).2⟩)
  have e (z) : π (q z) = σ.hom z := congrArg Subtype.val (MonoidHom.liftOfRightInverse_comp_apply ..)
  have s : Function.Surjective q := q.surjective'
  refine ⟨Y, l, q, _, ⟨⟨σ.ι, π, (q.isOpenMap.isQuotientMap q.continuous s).continuous_iff.2 ((funext e).symm ▸ σ.continuous :), s.forall.2 fun z => ?_, fun t => ?_⟩,
    ⟨irr.1, fun M c => irr.2 M fun z => e z ▸ c _⟩, rfl⟩, fun z => congrArg Matrix.trace (e z)⟩
  · rw [← map_inv, e, e, σ.unitary]
  · exact (congrArg π (q.map_real' t)).symm.trans ((e _).trans (σ.real t))

theorem two_mul_sub (σ : URep Z) (z : Z) : 2 * (σ.char 1 - σ.char z).re = ∑ i, ∑ j, ‖σ.hom z i j - σ.hom 1 i j‖ ^ 2 := by
  have (M : Matrix σ.ι σ.ι ℂ) : ∑ i, ∑ j, ‖M i j‖ ^ 2 = (M * star M).trace.re := by
    simp [Matrix.trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply]
  refine .trans ?_ (this (σ.hom z - σ.hom 1)).symm
  simp only [URep.char, map_one, star_sub, star_one, mul_sub, sub_mul, (σ.mem_unitary z).2, Matrix.trace_sub, mul_one, one_mul]
  simp only [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, sub_re, star_def, conj_re]
  ring

theorem quadratic (σ : URep Z) : ∃ C, ∀ z, (σ.char 1 - σ.char z).re ≤ C * dist (Z.phase z) 1 ^ 2 := by
  obtain ⟨C, -, -, h⟩ := FiniteCoverTheory.Linear.lipschitz_entries σ.hom σ.continuous
  refine ⟨(∑ _ : σ.ι, ∑ _ : σ.ι, C ^ 2) / 2, fun z => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' two_pos, two_mul_sub, ← σ.hom_phase z]
  simp only [Finset.sum_mul, ← mul_pow]
  gcongr with i _ j _
  simpa using h 0 (Z.phase z) 1 (by simp) (by simp) i j

theorem dual [FiniteCoverTheory.Linear Z] {S : Spectrum Z} {κ : Measure Z} (E : FiniteCoverTheory.Diffusion.Explicit S κ) {χ : Z → ℂ} (h : χ ∈ Irr Z) :
    ∃ c m, IsFourierDualMeasure (fun γ => (χ 1).re * S.m 1 (-γ) - S.m χ (-γ)) c m ∧ m {0} = ∫⁻ z, (Z.pos ⁻¹' {0}).indicator (fun z => .ofReal (χ 1 - χ z).re) z ∂κ := by
  obtain ⟨σ, -, rfl⟩ := id h
  set H : Z → ℝ := fun z => (σ.char 1 - σ.char z).re
  have H0 (z) : 0 ≤ H z := by have := two_mul_sub σ z; exact nonneg_of_mul_nonneg_right (this ▸ by positivity) two_pos
  have cH : Continuous H := continuous_re.comp (continuous_const.sub σ.continuous_char)
  have cp : Continuous Z.pos := Z.continuous_pos
  have mD : Measurable fun z => ENNReal.ofReal (Real.exp (-Z.pos z / 2) * H z) := by fun_prop
  have m0 := Z.measurable_pos (measurableSet_singleton 0)
  refine ⟨2 * ∫ g : Z.ker, H g ∂haar Z, (κ.withDensity fun z => .ofReal (Real.exp (-Z.pos z / 2) * H z)).map Z.pos, fun η d c => ?_, ?_⟩
  swap
  · rw [Measure.map_apply Z.measurable_pos (measurableSet_singleton 0), withDensity_apply _ m0, lintegral_indicator m0]
    exact setLIntegral_congr_fun m0 fun z e => by simp only [show Z.pos z = 0 from e]; simp [H]
  have t {ψ} (m : ψ ∈ polys Z) := flowTestFunctions.re_mem (smooth d 0) (compact c 0) m
  have s {ψ} (m : ψ ∈ Irr Z) := SlidingFunctions.Consequences.hasSum_character S m (smooth d 0) (compact c 0)
  have e : (σ.char 1).re • (fun z => (test η 0 (Z.pos z) * (1 : Z → ℂ) z).re) + (-1 : ℝ) • (fun z => (test η 0 (Z.pos z) * σ.char z).re) =
      fun z => η (Z.pos z) * Real.exp (-Z.pos z / 2) * H z := by
    ext z
    have : test η 0 (Z.pos z) = (η (Z.pos z) * Real.exp (-Z.pos z / 2) : ℝ) := by rw [test]; push_cast; congr 2; ring
    simp only [this, Pi.add_apply, Pi.smul_apply, smul_eq_mul, re_ofReal_mul, H, sub_re, Pi.one_apply, one_re]
    ring
  have t1 := (flowTestFunctions Z).smul_mem (σ.char 1).re (t (one_mem _))
  have t2 := (flowTestFunctions Z).smul_mem (-1) (t σ.char_mem)
  obtain ⟨i, f⟩ := E _ (add_mem t1 t2) (by
    obtain ⟨C, hC⟩ := quadratic σ
    obtain ⟨B, hB⟩ := (c.mul_right (f' := fun ξ => Real.exp (-ξ / 2))).exists_bound_of_continuous (d.continuous.mul (by fun_prop))
    refine ⟨B * |C|, fun z => ?_⟩
    rw [e, abs_mul, abs_of_nonneg (H0 z), mul_assoc B]
    refine mul_le_mul (hB _) ((hC z).trans ?_) (H0 z) ((norm_nonneg _).trans (hB 0))
    gcongr
    exacts [le_abs_self _, by simpa using FiniteCoverTheory.Linear.dist_phase_le z 1])
  rw [S.isTrace.add t1 t2, S.isTrace.smul _ (t (one_mem _)), S.isTrace.smul _ (t σ.char_mem), e] at f
  rw [e] at i
  have r (z) : (ENNReal.ofReal (Real.exp (-Z.pos z / 2) * H z)).toReal • η (Z.pos z) = η (Z.pos z) * Real.exp (-Z.pos z / 2) * H z := by
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (H0 z)), smul_eq_mul]; ring
  have top : ∀ᵐ z ∂κ, ENNReal.ofReal (Real.exp (-Z.pos z / 2) * H z) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  refine ⟨(integrable_map_measure d.continuous.aestronglyMeasurable Z.measurable_pos.aemeasurable).2
    ((integrable_withDensity_iff_integrable_smul' mD top).2 (by simpa only [Function.comp, r] using i)), ?_⟩
  have inv (t) (z) : H (Z.real t * z) = H z := by simp only [H, σ.char_real_mul]
  have a : mass (fun z => η (Z.pos z) * Real.exp (-Z.pos z / 2) * H z) = _ := integral_pos_mul (fun ξ => η ξ * Real.exp (-ξ / 2)) inv
  have b : comass (fun z => η (Z.pos z) * Real.exp (-Z.pos z / 2) * H z) = _ := .trans (integral_congr_ae (.of_forall fun z => by
    simp only [Flow.exp]
    rw [show Z.pos z / 2 = Z.pos z + -Z.pos z / 2 by ring, Real.exp_add]; ring)) (integral_pos_mul (fun ξ => η ξ * Real.exp (ξ / 2)) inv)
  convert ((s one_mem_irr).mul_left (σ.char 1).re).sub (s h) using 1
  · ext γ
    have := re_transform d c 0 γ
    rw [add_zero] at this
    rw [this]; ring
  rw [integral_map Z.measurable_pos.aemeasurable d.continuous.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul mD top]
  simp only [r, Real.cosh_eq, ← mul_div_assoc, mul_add, integral_div, ← neg_div]
  rw [integral_add (int d c (by fun_prop)) (int d c (by fun_prop))]
  rw [a, b] at f
  linarith

end GeneralLinearForms.EpsilonFactors₂.Cross
