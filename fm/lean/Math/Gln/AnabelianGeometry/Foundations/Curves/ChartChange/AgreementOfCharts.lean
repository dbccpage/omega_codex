import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.UniformizerTransfer
import Gln.AnabelianGeometry.Foundations.Curves.ChartChange.ClearingDenominators
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.ChartFixed
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

namespace AgreementOfCharts
section B
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem both (M : GaussModel b F) (t' : F)
    (h : IsFunField Ω F ∧ Transcendental Ω t' ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t' U ↔ ∃ i, M.V i = U)
    (w : M.SpecialFibrePlace) {δ δ' : F}
    (hδ : δ ∈ IntegralOverChart b (M.ch w)) (hδ1 : w.2.1.valuation (M.red w.1 δ) = 1)
    (hδy : δ * GaussModel.ch {M with t := t', ff := h} w ∈ IntegralOverChart b (M.ch w))
    (hδ' : δ' ∈ IntegralOverChart b (GaussModel.ch {M with t := t', ff := h} w)) (hδ'1 : w.2.1.valuation (M.red w.1 δ') = 1)
    (hδ'y : δ' * M.ch w ∈ IntegralOverChart b (GaussModel.ch {M with t := t', ff := h} w)) :
    (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t', ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧
    (∀ w', GaussModel.SameChartValues {M with t := t', ff := h} w w' ↔ M.SameChartValues w w') ∧
    (GaussModel.Gd {M with t := t', ff := h} w ↔ M.Gd w) := by
  have hV : ∀ i, ∀ a ∈ IntegralOverChart b (M.ch w), a ∈ M.V i := fun i a ha => mem_V_of_mem_integralOverChart M w i a ha
  have hV' : ∀ i, ∀ a ∈ IntegralOverChart b (GaussModel.ch {M with t := t', ff := h} w), a ∈ M.V i :=
    fun i a ha => mem_V_of_mem_integralOverChart ({M with t := t', ff := h} : GaussModel b F) w i a ha
  have hN := IntegralClosureMembership.scale b hδ hδy
  have hN' := IntegralClosureMembership.scale b hδ' hδ'y
  have hsm : ∀ w', GaussModel.SameChartValues {M with t := t', ff := h} w w' ↔ M.SameChartValues w w' := fun w' =>
    ⟨fun hs => ChartUniformizer.sm M w w' hV hV' hδ' hδ'1 hN' hs, fun hs => ChartUniformizer.sm M w w' hV' hV hδ hδ1 hN hs⟩
  refine ⟨fun Q => ⟨fun hq => ChartUniformizer.chartChange_values_transfer M w hV hV' hδ' hδ'1 hN' Q hq, fun hq => ChartUniformizer.chartChange_values_transfer M w hV' hV hδ hδ1 hN Q hq⟩,
    hsm, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun w' hs => h1 w' ((hsm w').2 hs), ChartUniformizer.unif M w hV' hV hδ1 hN hδ h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun w' hs => h1 w' ((hsm w').1 hs), ChartUniformizer.unif M w hV hV' hδ'1 hN' hδ' h2⟩

end B
end AgreementOfCharts
end PadicSections.G.LocalCurveModels
