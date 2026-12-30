import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.UnitaryDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.LongElementConjugation

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightTriangularIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem sc : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem ent_meas (a b : Fin r) : Measurable fun h : GL (Fin r) 𝕜 => h.val a b :=
  (Continuous.matrix_elem Units.continuous_val a b).measurable

theorem det_meas : Measurable fun h : GL (Fin r) 𝕜 => h.val.det :=
  (Continuous.matrix_det Units.continuous_val).measurable

theorem hY_meas : Measurable fun p : GL (Fin r) 𝕜 × (Fin r → Fin (n - r - 1) → 𝕜) => hY (n := n) p.1 p.2 := by
  unfold hY
  refine LastRowIntegrationFormula.gm_meas.comp (measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_)
  split_ifs
  · exact (ent_meas _ _).comp measurable_fst
  · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)
  all_goals exact measurable_const

theorem characterDiagonal_meas (x : CharacterEntry) (a : Fin r) : Measurable fun b : Tri r → 𝕜 => ch x (du b a) := by
  have h1 : Measurable (cc : 𝕜 → ℂ) := by unfold cc; fun_prop
  have h2 : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  have h3 : Measurable fun t : 𝕜 => if t = 0 then ch x (1 : 𝕜ˣ) else (cc t / ‖t‖) ^ x.1 * exp (x.2 * Real.log (md t)) := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const (Measurable.mul ?_ (by fun_prop))
    exact Measurable.pow_const (h1.div (by fun_prop)) _
  have e : (fun b : Tri r → 𝕜 => ch x (du b a)) = (fun t : 𝕜 => if t = 0 then ch x (1 : 𝕜ˣ) else (cc t / ‖t‖) ^ x.1 * exp (x.2 * Real.log (md t))) ∘ fun b : Tri r → 𝕜 => b (dgT a) := by
    funext b
    simp only [Function.comp, ArchimedeanRankinSelberg.du]
    split_ifs <;> rfl
  rw [e]
  exact h3.comp (measurable_pi_apply (dgT a))

theorem W_meas (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) :
    Measurable fun p : GL (Fin r) 𝕜 × (Fin r → Fin (n - r - 1) → 𝕜) => ‖W (sg n ^ r * hY p.1 p.2)‖ₑ :=
  ((hW.comp (continuous_const_mul _)).measurable.comp hY_meas).enorm

def DualIntegrandWeight (μ : Measure 𝕜) (n : ℕ) (W : GL (Fin n) 𝕜 → ℂ) (h : GL (Fin r) 𝕜) : ℝ≥0∞ :=
  (∫⁻ Y, ‖W (sg n ^ r * hY h Y)‖ₑ ∂muM μ r (n - r - 1)) * ENNReal.ofReal (md h.val.det ^ (-((n : ℝ) - r) / 2))

theorem sfM (μ : Measure 𝕜) [SigmaFinite μ] (r l : ℕ) : SigmaFinite (muM μ r l) := by
  unfold muM
  have : SigmaFinite (Measure.pi fun _ : Fin l => μ) := inferInstance
  infer_instance

theorem measurable_dualIntegrandWeight (μ : Measure 𝕜) [SigmaFinite μ] (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) : Measurable (DualIntegrandWeight (r := r) μ n W) := by
  have := sfM μ r (n - r - 1)
  have h2 : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  unfold DualIntegrandWeight
  refine Measurable.mul (W_meas W hW).lintegral_prod_right' ?_
  exact ((h2.comp det_meas).pow_const _).ennreal_ofReal

theorem G_meas (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W) (X : List CharacterEntry) (f : GL (Fin r) 𝕜 → ℂ) (hf : Continuous f) (σ : Fin r → ℝ)
    (he : ∀ (h o : GL (Fin r) 𝕜) Y, hY (n := n) (h * o) Y = hY h Y * up hr o) :
    Measurable fun p : (GL (Fin r) 𝕜 × (Tri r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) => UnfoldedIntegrandRight hr W X f p * ∏ a, (md (p.1.2 (dgT a)) ^ σ a : ℝ) := by
  have := sc (𝕜 := 𝕜) (n := r)
  have h2 : Measurable (md : 𝕜 → ℝ) := by unfold md; fun_prop
  have hd : ∀ (a : Fin r) (s : ℝ), Measurable fun p : (GL (Fin r) 𝕜 × (Tri r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) => ((md (p.1.2 (dgT a)) ^ s : ℝ) : ℂ) := fun a s =>
    Complex.measurable_ofReal.comp ((h2.comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))).pow_const _)
  unfold UnfoldedIntegrandRight
  simp only [mul_assoc (sg n ^ r), ← he]
  refine Measurable.mul (Measurable.mul (Measurable.mul ?_ ?_) ?_) ?_
  · exact (hf.comp (continuous_const_mul _)).measurable.comp (measurable_fst.comp measurable_fst)
  · refine (hW.comp (continuous_const_mul _)).measurable.comp (hY_meas.comp (Measurable.prodMk ?_ measurable_snd))
    exact (LowerTriangularIntegration.measurable_lw.comp (measurable_snd.comp measurable_fst)).mul (measurable_fst.comp measurable_fst)
  · exact Finset.measurable_prod _ fun a _ => ((characterDiagonal_meas _ a).comp (measurable_snd.comp measurable_fst)).mul (hd a _)
  · exact Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun a _ => (h2.comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))).pow_const _)

end GeneralLinearForms.Proofs₂.RightTriangularIntegral
