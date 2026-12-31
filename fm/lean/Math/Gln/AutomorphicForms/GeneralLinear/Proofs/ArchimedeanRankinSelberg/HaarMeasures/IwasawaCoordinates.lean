import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GroupIntegrals.QuotientIntegralHolomorphy
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.ScalarMultiples

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegrationFormula₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.IwasawaIntegrationMeasure GeneralLinearForms.Proofs₂.IwasawaIntegrandMeasurability

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

abbrev UnipotentCoordinates₄ (𝕜 : Type) (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2} → 𝕜
abbrev TT (𝕜 : Type) (n : ℕ) := Fin n → 𝕜

def ρρ (t : TT 𝕜 n) : ℝ≥0∞ := ENNReal.ofReal (∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n))

theorem mρ : Measurable (ρρ : TT 𝕜 n → ℝ≥0∞) := by
  unfold ρρ md
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun i _ => ?_)
  exact (((measurable_pi_apply i).norm).pow_const _).pow_const _

theorem mnN : Measurable (nN : UnipotentCoordinates₄ 𝕜 n → GL (Fin n) 𝕜) := by
  unfold nN
  refine GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_meas.comp (measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_)
  by_cases h1 : a = b
  · simp [h1]
  · by_cases h2 : a < b
    · simp only [if_neg h1, dif_pos h2]; exact measurable_pi_apply _
    · simp [h1, h2]

theorem measurable_diagonal_gl : Measurable fun t : TT 𝕜 n => gm (of.symm (diagonal t) : Mx n 𝕜) := by
  refine GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_meas.comp (measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_)
  show Measurable fun t : Fin n → 𝕜 => diagonal t a b
  by_cases hab : a = b
  · subst hab; simpa using measurable_pi_apply a
  · simp [Matrix.diagonal_apply_ne _ hab]

theorem mψ : Measurable fun p : UnipotentCoordinates₄ 𝕜 n × TT 𝕜 n => nN p.1 * gm (of.symm (diagonal p.2) : Mx n 𝕜) :=
  (mnN.comp measurable_fst).mul (measurable_diagonal_gl.comp measurable_snd)

theorem mΦ : Measurable fun q : (UnipotentCoordinates₄ 𝕜 n × TT 𝕜 n) × GL (Fin n) 𝕜 => nN q.1.1 * gm (of.symm (diagonal q.1.2) : Mx n 𝕜) * q.2 :=
  (mψ.comp measurable_fst).mul measurable_snd

theorem mapΦ (μ : Measure 𝕜) [SigmaFinite μ] (ν : Measure (GL (Fin n) 𝕜)) [SFinite ν] (c : ℝ) (h : ((mB μ n).prod ν).map (fun x => x.1 * x.2) = ENNReal.ofReal c • mG μ n) :
    ((((Measure.pi fun _ => μ : Measure (UnipotentCoordinates₄ 𝕜 n)).prod ((Measure.pi fun _ => μ : Measure (TT 𝕜 n)).withDensity ρρ)).prod ν).map
      fun q => nN q.1.1 * gm (of.symm (diagonal q.1.2) : Mx n 𝕜) * q.2) = ENNReal.ofReal c • mG μ n := by
  rw [← h]
  have e1 : (mB μ n).prod ν = (((Measure.pi fun _ => μ : Measure (UnipotentCoordinates₄ 𝕜 n)).prod ((Measure.pi fun _ => μ : Measure (TT 𝕜 n)).withDensity ρρ)).prod ν).map
      (Prod.map (fun p : UnipotentCoordinates₄ 𝕜 n × TT 𝕜 n => nN p.1 * gm (of.symm (diagonal p.2) : Mx n 𝕜)) id) := by
    rw [← Measure.map_prod_map _ _ mψ measurable_id, Measure.map_id]; rfl
  have hm : Measurable fun x : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => x.1 * x.2 := measurable_fst.mul measurable_snd
  rw [e1, Measure.map_map hm (mψ.prodMap measurable_id)]
  rfl

end GeneralLinearForms.Proofs₂.IwasawaIntegrationFormula₃
