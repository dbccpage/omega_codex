import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.DegreeOneTraceIndependence

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Proofs₂.SeparationLinearIndependence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

theorem main : EisensteinSums.St_i1 → TermsLinearlyIndependent := by
  intro h F M _ _ _ _ _ S₀ SM h1 h2 h3
  have h0 := h F M S₀ SM h1 h2 h3
  exact LinearIndependent.of_comp
    (LinearMap.funLeft ℂ ℂ (fun u : {u : Pl M // u ∉ SM ∧ HasResidueDegreeOne F u} => (⟨(u.1, 1), u.2⟩ : DegreeOnePlacePairs F SM))) h0

end GeneralLinearForms.Proofs₂.SeparationLinearIndependence
