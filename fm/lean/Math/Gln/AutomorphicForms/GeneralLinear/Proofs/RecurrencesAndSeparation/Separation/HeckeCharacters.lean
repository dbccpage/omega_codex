import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.LinearIndependence

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SeparationHeckeCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.ComplexPlaces GeneralLinearForms.RecurrencesAndSeparation

theorem main : ComplexPlaces.UnramifiedCharactersIndependent → UnitaryHeckeCharacterPowers := by
  intro h k _ _ V fd hfd
  obtain ⟨κ, hF, hκ⟩ := h k V fd hfd
  refine ⟨κ, hF, fun S j => ?_⟩
  obtain ⟨μ, hμ⟩ := hκ j
  exact ⟨μ, fun v _ => hμ v⟩

end GeneralLinearForms.Proofs₂.SeparationHeckeCharacters
