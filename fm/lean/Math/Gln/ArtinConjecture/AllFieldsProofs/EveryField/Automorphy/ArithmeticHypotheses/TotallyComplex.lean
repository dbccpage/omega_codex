import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.HeckeCharacters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open ArtinSoluble ArtinSoluble.L

theorem settingFieldTotallyComplex_holds : SettingFieldTotallyComplex := fun p _ D K _ h =>
  Fam.Hecke.totallyComplex D.B.toZ K fun g m => by
    have m' : ofAbsGaloisRat p g ∈ D.K.K := h.symm ▸ (show toAbsoluteGalois p (ofAbsGaloisRat p g) ∈ K.fixingSubgroup by rwa [toAbsGaloisRat_ofAbsGaloisRat])
    have e : ofAbsGaloisRat p g ∈ D.B.LimitFieldOfE := D.E_eq ▸ (D.K_le_k m').2
    have e' : toAbsoluteGalois p (ofAbsGaloisRat p g) ∈ D.B.E := e
    rwa [toAbsGaloisRat_ofAbsGaloisRat] at e'

end ArtinAllFieldsProofs.EfAuto
