import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.TateFunctionalEquation

open Complex MeasureTheory SchwartzMap FourierTransform
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneVariableFourierTransform
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

@[reducible] def innerProductStructure : InnerProductSpace ℝ 𝕜 :=
  { (inferInstance : NormedSpace ℝ 𝕜) with
    inner := fun x y => RCLike.re (conj x * y)
    norm_sq_eq_re_inner := fun x => by
      show ‖x‖ ^ 2 = RCLike.re (conj x * x)
      rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    conj_inner_symm := fun x y => by
      simp only [conj_trivial]
      rw [← RCLike.conj_re]; simp [mul_comm]
    add_left := fun x y z => by simp [add_mul]
    smul_left := fun x y r => by
      simp [RCLike.real_smul_eq_coe_mul, mul_assoc] }

attribute [local instance] innerProductStructure

lemma inner_def (x y : 𝕜) : ⟪x, y⟫ = RCLike.re (conj x * y) := rfl

lemma dpos : 0 < (dd 𝕜 : ℝ) := by
  have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  unfold dd; exact_mod_cast this

def A : 𝕜 ≃L[ℝ] 𝕜 :=
  (RCLike.conjCLE (K := 𝕜)).trans
    (LinearEquiv.smulOfNeZero ℝ 𝕜 (-(dd 𝕜 : ℝ)) (neg_ne_zero.2 dpos.ne')).toContinuousLinearEquiv

lemma A_apply (y : 𝕜) : A y = (-(dd 𝕜 : ℝ)) • conj y := rfl

lemma inner_A (x y : 𝕜) : ⟪x, A y⟫ = -(dd 𝕜 : ℝ) * RCLike.re (x * y) := by
  rw [A_apply, inner_smul_right, inner_def, ← map_mul, RCLike.conj_re]

lemma inner_A' (x y : 𝕜) : ⟪A x, y⟫ = -(dd 𝕜 : ℝ) * RCLike.re (x * y) := by
  rw [real_inner_comm, inner_A, mul_comm y x]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma f1_eq (c : NNReal) (Φ : 𝕜 → ℂ) (y : 𝕜) :
    F1 (c • (volume : Measure 𝕜)) Φ y = c * 𝓕 Φ (A y) := by
  unfold F1
  rw [integral_smul_nnreal_measure, Real.fourier_eq', NNReal.smul_def, Complex.real_smul]
  congr 2
  funext x
  rw [inner_A, smul_eq_mul, mul_comm, ek]
  congr 2
  push_cast; ring

lemma four_comp (g : 𝕜 → ℂ) (x : 𝕜) :
    𝓕 (fun v => g (A v)) (A x) = ((dd 𝕜 : ℂ) ^ dd 𝕜)⁻¹ * 𝓕 g x := by
  rw [Real.fourier_eq', Real.fourier_eq']
  have h1 : ∀ v : 𝕜, cexp (↑(-2 * Real.pi * ⟪v, A x⟫) * I) • g (A v)
      = (fun u : 𝕜 => cexp (↑(-2 * Real.pi * ⟪u, x⟫) * I) • g u) ((-(dd 𝕜 : ℝ)) • (RCLike.conjLIE (K := 𝕜)) v) := by
    intro v
    have : (-(dd 𝕜 : ℝ)) • (RCLike.conjLIE (K := 𝕜)) v = A v := rfl
    simp only [this, inner_A, inner_A']
  simp_rw [h1]
  rw [(RCLike.conjLIE (K := 𝕜)).measurePreserving.integral_comp
    (RCLike.conjLIE (K := 𝕜)).toHomeomorph.measurableEmbedding
    (fun w => (fun u : 𝕜 => cexp (↑(-2 * Real.pi * ⟪u, x⟫) * I) • g u) ((-(dd 𝕜 : ℝ)) • w))]
  have h2 := Measure.integral_comp_smul (volume : Measure 𝕜)
    (fun u : 𝕜 => cexp (↑(-2 * Real.pi * ⟪u, x⟫) * I) • g u) (-(dd 𝕜 : ℝ))
  refine h2.trans ?_
  rw [Complex.real_smul]
  congr 1
  rw [abs_inv, abs_pow, abs_neg, abs_of_pos dpos]
  push_cast
  rfl

end GeneralLinearForms.Proofs₂.OneVariableFourierTransform
