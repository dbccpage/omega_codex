import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.AllRanks
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.DensityOfZeros
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.BurnsideLacunarity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.TorusAnnihilator
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.FiniteQuotientGalois
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.HodgeGeneratesIdentityComponent
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.DataLaws
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.InertiaFrobenius
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.Restriction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.BaseChangeLevelOne
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.SatoTateComponents.ComplexMultiplication

namespace GeneralLinearForms.Link.SatoTateComponents

theorem lacunary_iff_not_lieIrreducible (K : Type) [Field K] [NumberField K] : LacunaryIffNotLieIrreducible K := lacunary_iff_of_zero_density K (s_zero K)

theorem final : End :=
  have d := s_data (fun K _ _ => s_zero K) s_field
  ⟨levelOne, fun K _ _ => ⟨free_of d K, fun t => allRanks_of (s_scene (satoTateComponentsRichField_of_place s_place) d s_hodge) (s_mult s_ann s_hodge) (fun K _ _ => lacunary_iff_not_lieIrreducible K) t K⟩⟩

end GeneralLinearForms.Link.SatoTateComponents
