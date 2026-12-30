import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GroupIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.Main
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BoundedKernelOperators

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionNormBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability (measurable_extendByZero₂)
open GeneralLinearForms.Proofs₂.RealGroupAdmissibility (continuous_archEmbedding)
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

lemma extendByZero_mul₂ (F G : GL (Fin n) 𝕜 → ℂ) (x : Mx n 𝕜) : ex0 (fun y => F y * G y) x = ex0 F x * ex0 G x := by
  unfold ex0; split_ifs <;> simp

lemma e_mul (F G : GL (Fin n) 𝕜 → ℂ) : (fun x : Mx n 𝕜 => ex0 (fun y => F y * G y) x / md (of x).det ^ n) = fun x => ex0 G x * (ex0 F x / md (of x).det ^ n) := by
  funext x; rw [extendByZero_mul₂]; ring

lemma norm_extendByZero_le (G : GL (Fin n) 𝕜 → ℂ) (C : ℝ) (h0 : 0 ≤ C) (hb : ∀ x, ‖G x‖ ≤ C) (x : Mx n 𝕜) : ‖ex0 G x‖ ≤ C := by
  unfold ex0; split_ifs
  · exact hb _
  · simpa using h0

lemma groupIntegrable_mul_of_bounded {F G : GL (Fin n) 𝕜 → ℂ} (hF : IGc μ F) (hG : Continuous G) (C : ℝ) (h0 : 0 ≤ C) (hb : ∀ x, ‖G x‖ ≤ C) :
    IGc μ (fun x => F x * G x) := by
  unfold IGc at *
  rw [e_mul]
  exact hF.bdd_mul (c := C) (measurable_extendByZero₂ G hG).aestronglyMeasurable (ae_of_all _ (norm_extendByZero_le G C h0 hb))

lemma norm_groupIntegral_mul_le {F G : GL (Fin n) 𝕜 → ℂ} (hF : IGc μ F) (C : ℝ) (h0 : 0 ≤ C) (hb : ∀ x, ‖G x‖ ≤ C) :
    ‖GeneralLinearIntegral μ (fun x => F x * G x)‖ ≤ (∫ x : Mx n 𝕜, ‖ex0 F x / md (of x).det ^ n‖ ∂muM μ n n) * C := by
  unfold GeneralLinearIntegral
  rw [e_mul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hF.norm.mul_const C) (ae_of_all _ fun x => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_extendByZero_le G C h0 hb x) (norm_nonneg _)

theorem main : AdelicAnalysis.St_cmp → IntegrableKernelOperatorBounded := by
  intro _ k _ _ _ 𝕜 _ _ _ μ ι _ A n i F _ _ hI
  have hc : ∀ (w : AdelicBoundedContinuous k n) g, Continuous fun x : GL (Fin n) 𝕜 => w (g * jA A i x) := fun w g =>
    w.continuous.comp (continuous_const.mul (continuous_archEmbedding A i))
  have h1 : ∀ (w : AdelicBoundedContinuous k n) g, IGc μ fun x => F x * w (g * jA A i x) := fun w g =>
    groupIntegrable_mul_of_bounded μ hI (hc w g) ‖w‖ (norm_nonneg _) fun x => w.norm_coe_le_norm _
  refine ⟨h1, fun a w w' => ?_, ∫ x : Mx n 𝕜, ‖ex0 F x / md (of x).det ^ n‖ ∂muM μ n n, integral_nonneg fun _ => norm_nonneg _, fun w g => ?_⟩
  · funext g
    have i1 := h1 w g
    have i2 := h1 w' g
    unfold IGc at i1 i2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    unfold cJ GeneralLinearIntegral
    rw [← integral_const_mul, ← integral_add (i1.const_mul a) i2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ex0]
    split_ifs
    · simp only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul, Pi.add_apply, smul_eq_mul]; ring
    · simp
  · exact norm_groupIntegral_mul_le μ hI ‖w‖ (norm_nonneg _) fun x => w.norm_coe_le_norm _

end GeneralLinearForms.Proofs₂.ConvolutionNormBound
