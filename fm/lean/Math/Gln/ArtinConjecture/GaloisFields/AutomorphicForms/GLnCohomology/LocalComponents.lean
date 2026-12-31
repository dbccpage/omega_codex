import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IsotypicSpace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
set_option autoImplicit false
open NumberField
noncomputable section

theorem ArtinGalois.ZCoh.locExAll_holds : ArtinGalois.ZCoh.LocExAll := by
  unfold ArtinGalois.ZCoh.LocExAll ArtinGalois.ZCoh.LocExL
  intro L f hn hf w
  exact ArtinGaloisProofs.LocalComponentExistence₂.loc_ex' f hn hf w
