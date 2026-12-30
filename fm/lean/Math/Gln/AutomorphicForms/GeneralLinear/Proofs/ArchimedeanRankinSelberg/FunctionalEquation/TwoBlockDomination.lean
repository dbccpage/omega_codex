import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.ParabolicInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.BorelIntegralFormula

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoBlockProductFunctionalEquation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {i l n : ℕ}

theorem sc : SecondCountableTopology (GL (Fin n) 𝕜) := by
  have h1 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → 𝕜))
  have h2 : SecondCountableTopology (Matrix (Fin n) (Fin n) 𝕜)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

theorem detUnit_continuous : Continuous (dt : GL (Fin n) 𝕜 → 𝕜ˣ) :=
  Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val, Continuous.matrix_det Units.continuous_coe_inv⟩

lemma decay_schwartz {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : 𝓢(E, ℂ)) : IsContinuousRapidlyDecreasing₂ (X : E → ℂ) := by
  refine ⟨X.continuous, fun N => ⟨2 ^ N * ((Finset.Iic (N, 0)).sup fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) X, fun x => ?_⟩⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) (le_refl N) (le_refl 0) X x
  rw [norm_iteratedFDeriv_zero] at this
  rw [mul_comm]; exact this

def E2 (G : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (p : Mx i 𝕜 × Mx l 𝕜) : ℂ := ex0 (fun m₁ => ex0 (fun m₂ => G m₁ m₂) p.2) p.1

lemma E2_of_isUnit (G : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (p : Mx i 𝕜 × Mx l 𝕜) (h1 : IsUnit (of p.1)) (h2 : IsUnit (of p.2)) : E2 G p = G h1.unit h2.unit := by
  simp [E2, ex0, h1, h2]
lemma E2_n1 (G : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (p : Mx i 𝕜 × Mx l 𝕜) (h1 : ¬ IsUnit (of p.1)) : E2 G p = 0 := by
  simp [E2, ex0, h1]
lemma E2_n2 (G : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (p : Mx i 𝕜 × Mx l 𝕜) (h2 : ¬ IsUnit (of p.2)) : E2 G p = 0 := by
  simp [E2, ex0, h2]

lemma E2_eq (G : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (p : Mx i 𝕜 × Mx l 𝕜) :
    E2 G p = if IsUnit (of p.1) ∧ IsUnit (of p.2) then G (gm p.1) (gm p.2) else 0 := by
  by_cases h1 : IsUnit (of p.1)
  · by_cases h2 : IsUnit (of p.2)
    · rw [E2_of_isUnit G p h1 h2, if_pos ⟨h1, h2⟩]; simp [gm, h1, h2]
    · rw [E2_n2 G p h2, if_neg fun h => h2 h.2]
  · rw [E2_n1 G p h1, if_neg fun h => h1 h.1]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma measurableSet_isUnit_matrix : MeasurableSet {M : Mx n 𝕜 | IsUnit (of M)} := by
  have hd : Continuous fun M : Mx n 𝕜 => (of M).det := Continuous.matrix_det continuous_id
  have : {M : Mx n 𝕜 | IsUnit (of M)} = {M | (of M).det ≠ 0} := by
    ext M; simp [Matrix.isUnit_iff_isUnit_det]
  rw [this]; exact (isOpen_ne_fun hd continuous_const).measurableSet

lemma E2_meas (G : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (hG : Measurable fun q : GL (Fin i) 𝕜 × GL (Fin l) 𝕜 => G q.1 q.2) : Measurable (E2 G) := by
  have e : E2 G = fun p => if IsUnit (of p.1) ∧ IsUnit (of p.2) then G (gm p.1) (gm p.2) else 0 := funext (E2_eq G)
  rw [e]
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurable_fst measurableSet_isUnit_matrix).inter (measurable_snd measurableSet_isUnit_matrix)
  · exact hG.comp ((GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure.gm_meas.comp measurable_fst).prodMk (GeneralLinearForms.Proofs₂.BorelSubgroupHaarMeasure.gm_meas.comp measurable_snd))

lemma sfM (μ : Measure 𝕜) [SigmaFinite μ] (r l : ℕ) : SigmaFinite (muM μ r l) := by
  unfold muM
  have : SigmaFinite (Measure.pi fun _ : Fin l => μ) := inferInstance
  infer_instance

lemma dom (μ : Measure 𝕜) (G G₀ : GL (Fin i) 𝕜 → GL (Fin l) 𝕜 → ℂ) (hG : Measurable fun q : GL (Fin i) 𝕜 × GL (Fin l) 𝕜 => G q.1 q.2) (h0 : IntegrableOnGLProduct μ G₀) (C : ℝ)
    (h : ∀ m₁ m₂, ‖G m₁ m₂‖ ≤ C * ‖G₀ m₁ m₂‖) : IntegrableOnGLProduct μ G := by
  have hd : Measurable fun p : Mx i 𝕜 × Mx l 𝕜 => ((md (of p.1).det ^ i * md (of p.2).det ^ l : ℝ) : ℂ) := by
    have h2 : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop
    have d1 : Continuous fun M : Mx i 𝕜 => (of M).det := Continuous.matrix_det continuous_id
    have d2 : Continuous fun M : Mx l 𝕜 => (of M).det := Continuous.matrix_det continuous_id
    exact (Complex.continuous_ofReal.comp ((((h2.comp d1).comp continuous_fst).pow i).mul (((h2.comp d2).comp continuous_snd).pow l))).measurable
  refine Integrable.mono' (h0.norm.const_mul C) ((E2_meas G hG).div hd).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  show ‖E2 G p / _‖ ≤ C * ‖E2 G₀ p / _‖
  rw [norm_div, norm_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  by_cases h1 : IsUnit (of p.1)
  · by_cases h2 : IsUnit (of p.2)
    · rw [E2_of_isUnit G p h1 h2, E2_of_isUnit G₀ p h1 h2]; exact h _ _
    · rw [E2_n2 G p h2, E2_n2 G₀ p h2]; simp
  · rw [E2_n1 G p h1, E2_n1 G₀ p h1]; simp

end GeneralLinearForms.Proofs₂.TwoBlockProductFunctionalEquation
