import Gln.ArtinConjecture.GaloisFields.Analysis.SpectralTheorem.SesquilinearForm
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory BoundedContinuousFunction Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CommutingSpectralTheorem

variable {ι : Type} [Countable ι] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
variable {T : ι → H →L[ℂ] H} {μ : H → Measure (ι → ℂ)} {hat : ((ι → ℂ) →ᵇ ℂ) → H →L[ℂ] H}

theorem mass (hC : Calc T μ hat) (v : H) : (μ v).real Set.univ = ‖v‖ ^ 2 := by
  have h := hC.int 1 v
  rw [hC.one, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K] at h
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, integral_const] at h
  rw [Complex.real_smul, mul_one] at h
  have h' : ((μ v).real Set.univ : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; exact h
  exact Complex.ofReal_injective h'

theorem coef (c z : ℂ) (r : ℝ) (hc : ‖c‖ = 1/4) (hz : ‖z‖ ≤ r) : ‖c * z‖ ≤ 1/4 * r := by
  rw [norm_mul, hc]; linarith

theorem norm_sesquilinearForm_le_mul_sq_add_sq (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (a b : H) :
    ‖sf μ f a b‖ ≤ B * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have := hC.fin
  have t : ∀ v, ‖∫ x, (1 : (ι → ℂ) → ℂ) x * f x ∂μ v‖ ≤ B * ‖v‖ ^ 2 := by
    intro v
    rw [← mass hC v]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x => by simpa using hB x)
  have p1 := parallelogram_law_with_norm ℂ b a
  have p2 := parallelogram_law_with_norm ℂ b (I • a)
  rw [norm_smul, Complex.norm_I, one_mul] at p2
  simp only [sf, E, SL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hq : ∀ (c : ℂ) v, ‖c‖ = 1/4 → ‖c * ∫ x, (1 : (ι → ℂ) → ℂ) x * f x ∂μ v‖ ≤ 1/4 * (B * ‖v‖ ^ 2) :=
    fun c v hc => coef _ _ _ hc (t v)
  refine ((norm_add_le _ _).trans (add_le_add (hq _ _ ?_) ((norm_add_le _ _).trans (add_le_add
    (hq _ _ ?_) ((norm_add_le _ _).trans (add_le_add (hq _ _ ?_) (hq _ _ ?_))))))).trans (le_of_eq ?_)
  · norm_num [norm_div]
  · norm_num [norm_div]
  · norm_num [norm_div]
  · norm_num [norm_div]
  · linear_combination (B / 4) * (p1 + p2)


theorem sesquilinearForm_zero_left (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (b : H) : sf μ f 0 b = 0 := by
  have := sesquilinearForm_smul_left hC f hf 0 0 b; simpa using this

theorem sesquilinearForm_zero_right (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (a : H) : sf μ f a 0 = 0 := by
  have := sesquilinearForm_smul_right hC f hf 0 a 0; simpa using this

theorem norm_sesquilinearForm_le_two_mul_norm_mul_norm (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B)
    (a b : H) : ‖sf μ f a b‖ ≤ 2 * B * ‖a‖ * ‖b‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [sesquilinearForm_zero_left hC f hf]; simp
  rcases eq_or_ne b 0 with rfl | hb
  · rw [sesquilinearForm_zero_right hC f hf]; simp
  have na : 0 < ‖a‖ := norm_pos_iff.2 ha
  have nb : 0 < ‖b‖ := norm_pos_iff.2 hb
  set t := Real.sqrt (‖b‖ / ‖a‖) with ht
  have tpos : 0 < t := Real.sqrt_pos.2 (div_pos nb na)
  have t2 : t ^ 2 = ‖b‖ / ‖a‖ := Real.sq_sqrt (div_pos nb na).le
  have e : sf μ f a b = sf μ f ((t : ℂ) • a) (((t⁻¹ : ℝ) : ℂ) • b) := by
    rw [sesquilinearForm_smul_left hC f hf, sesquilinearForm_smul_right hC f hf, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ tpos.ne', Complex.ofReal_one, one_mul]
  rw [e]
  refine (norm_sesquilinearForm_le_mul_sq_add_sq hC f B hB _ _).trans (le_of_eq ?_)
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg tpos.le,
    Real.norm_of_nonneg (inv_pos.2 tpos).le, mul_pow, mul_pow, inv_pow, t2]
  field_simp
  ring

def bForm (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun a b => sf μ f a b)
    (sesquilinearForm_add_left hC f hf) (fun c a b => by rw [sesquilinearForm_smul_left hC f hf, smul_eq_mul])
    (sesquilinearForm_add_right hC f hf) (fun c a b => by rw [sesquilinearForm_smul_right hC f hf, smul_eq_mul]; rfl)).mkContinuous₂
    (2 * max (Classical.choose hf.2) 0) (fun a b => norm_sesquilinearForm_le_two_mul_norm_mul_norm hC f hf _
      (fun x => (Classical.choose_spec hf.2 x).trans (le_max_left _ _)) a b)

open Classical in
def Phi (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) : H →L[ℂ] H :=
  if hf : IsBoundedMeasurableFun f then ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin
    (bForm hC f hf)) else 0

theorem Phi_inner (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (a b : H) :
    ⟪a, Phi hC f b⟫_ℂ = sf μ f a b := by
  rw [Phi, dif_pos hf, ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem Phi_eq (hC : Calc T μ hat) (f : (ι → ℂ) → ℂ) (hf : IsBoundedMeasurableFun f) (X : H →L[ℂ] H)
    (h : ∀ a b, sf μ f a b = ⟪a, X b⟫_ℂ) : Phi hC f = X := by
  ext b; refine ext_inner_left ℂ fun a => ?_
  rw [Phi_inner hC f hf, h]

end ArtinGaloisProofs.CommutingSpectralTheorem
