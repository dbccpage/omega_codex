import Gln.AutomorphicForms.GeneralLinear.Proofs.HeckeCharacterExistence.UnramifiedFrobenius

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeGaloisPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Hk

theorem main : GeneralLinearForms.NumberFieldPlaces.St_up → St_gal := by
  intro _ k K _ _ _ _ _ _
  exact ⟨gal_one, gal_mul, gal_under, gal_trans, gal_split, gal_frob⟩

end GeneralLinearForms.Proofs₂.HeckeGaloisPlaces
