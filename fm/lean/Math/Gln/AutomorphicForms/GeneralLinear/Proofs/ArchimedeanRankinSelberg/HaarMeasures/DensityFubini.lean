import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.HaarMeasures.IwasawaCoordinates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegrationFormula₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

section abs
variable {U T G G' : Type} [MeasurableSpace U] [MeasurableSpace T] [MeasurableSpace G] [MeasurableSpace G']
  (m1 : Measure U) (m2 : Measure T) (ν : Measure G) [SFinite m1] [SFinite m2] [SFinite ν] (ρ : T → ℝ≥0∞) (hρ : Measurable ρ)

include hρ in
theorem lintegral_prod_withDensity_prod (f : (U × T) × G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q, f q ∂((m1.prod (m2.withDensity ρ)).prod ν) = ∫⁻ o, ∫⁻ t, ∫⁻ u, f ((u, t), o) * ρ t ∂m1 ∂m2 ∂ν := by
  rw [lintegral_prod_symm _ hf.aemeasurable]
  congr 1; funext o
  have hpm : Measurable fun a : U × T => ((a, o) : (U × T) × G) := measurable_id.prodMk measurable_const
  have h1 : Measurable fun a : U × T => f (a, o) := hf.comp hpm
  rw [lintegral_prod_symm _ h1.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ hρ h1.lintegral_prod_left']
  congr 1; funext t
  have hpu : Measurable fun u : U => ((u, t) : U × T) := measurable_id.prodMk measurable_const
  have h2 : Measurable fun u : U => f ((u, t), o) := h1.comp hpu
  rw [Pi.mul_apply, ← lintegral_const_mul _ h2]
  congr 1; funext u
  rw [mul_comm]

def eA : (G × T) × U ≃ᵐ (U × T) × G :=
  (MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodComm

theorem measurePreserving_eA (B : Measure T) [SFinite B] : MeasurePreserving (eA : (G × T) × U ≃ᵐ (U × T) × G) ((ν.prod B).prod m1) ((m1.prod B).prod ν) := by
  have h1 := measurePreserving_prodAssoc ν B m1
  have h2 : MeasurePreserving (Prod.map id Prod.swap) (ν.prod (B.prod m1)) (ν.prod (m1.prod B)) := (MeasurePreserving.id ν).prod Measure.measurePreserving_swap
  have h3 : MeasurePreserving Prod.swap (ν.prod (m1.prod B)) ((m1.prod B).prod ν) := Measure.measurePreserving_swap
  exact h3.comp (h2.comp h1)

include hρ in
theorem integral_prod_withDensity_prod (hfin : ∀ t, ρ t < ⊤) (K : (U × T) × G → ℂ) (iK : Integrable K ((m1.prod (m2.withDensity ρ)).prod ν)) :
    Integrable (fun p : G × T => (ρ p.2).toReal • ∫ u, K ((u, p.2), p.1) ∂m1) (ν.prod m2) ∧
    ∫ q, K q ∂((m1.prod (m2.withDensity ρ)).prod ν) = ∫ p : G × T, (ρ p.2).toReal • ∫ u, K ((u, p.2), p.1) ∂m1 ∂(ν.prod m2) := by
  have hmp := measurePreserving_eA m1 ν (m2.withDensity ρ)
  have iE : Integrable (fun q : (G × T) × U => K ((q.2, q.1.2), q.1.1)) ((ν.prod (m2.withDensity ρ)).prod m1) := (hmp.integrable_comp_emb eA.measurableEmbedding).mpr iK
  have v1 : ∫ q, K q ∂((m1.prod (m2.withDensity ρ)).prod ν) = ∫ q : (G × T) × U, K ((q.2, q.1.2), q.1.1) ∂((ν.prod (m2.withDensity ρ)).prod m1) :=
    (hmp.integral_comp eA.measurableEmbedding K).symm
  have iJ : Integrable (fun p : G × T => ∫ u, K ((u, p.2), p.1) ∂m1) (ν.prod (m2.withDensity ρ)) := iE.integral_prod_left
  have v2 : ∫ q, K q ∂((m1.prod (m2.withDensity ρ)).prod ν) = ∫ p : G × T, ∫ u, K ((u, p.2), p.1) ∂m1 ∂(ν.prod (m2.withDensity ρ)) := by
    rw [v1]; exact integral_prod _ iE
  have hpw : ν.prod (m2.withDensity ρ) = (ν.prod m2).withDensity fun z => ρ z.2 := prod_withDensity_right hρ
  rw [hpw] at iJ v2
  have hlt : ∀ᵐ p ∂ν.prod m2, ρ p.2 < ⊤ := Filter.Eventually.of_forall fun p => hfin p.2
  have mρ2 : Measurable fun z : G × T => ρ z.2 := hρ.comp measurable_snd
  refine ⟨(integrable_withDensity_iff_integrable_smul' mρ2 hlt).mp iJ, ?_⟩
  rw [v2, integral_withDensity_eq_integral_toReal_smul mρ2 hlt]
end abs

end GeneralLinearForms.Proofs₂.IwasawaIntegrationFormula₃
