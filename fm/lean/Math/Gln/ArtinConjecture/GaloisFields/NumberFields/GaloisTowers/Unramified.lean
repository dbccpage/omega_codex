import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.FieldConstruction
import Gln.ArtinConjecture.GaloisFields.Families.DatumExtension.SplitCompletely
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.fields
open DworkFamily.St ArtinGalois.DeepPlaceCyclicExtension
open ArtinGalois.GaloisTowerLayers (IsPrimeDegreeGaloisStep NormalQ)

theorem unram {A A' : Fld} [NumberField A] [NumberField A'] (h : A ≤ A') (v : RamanujanSelberg.Pl A)
    (hD : ∀ Q : Ideal Zb, ArtinGalois.Fam.Lies Q v → DecompositionGroupAt Q ⊓ Gal A ≤ Gal A') (P : RamanujanSelberg.Pl A')
    (hP : letI := ArtinGalois.alg h; P.asIdeal.under (𝓞 A) = v.asIdeal) : letI := ArtinGalois.alg h; P.asIdeal.ramificationIdx (𝓞 A) = 1 :=
  (ArtinGaloisProofs.PlacesOverExtension.ramificationIdx_inertiaDeg_eq_one h hD ((ArtinGaloisProofs.PlacesOverExtension.placeOver_iff h P v).2 hP)).1

end ArtinGaloisProofs.fields
