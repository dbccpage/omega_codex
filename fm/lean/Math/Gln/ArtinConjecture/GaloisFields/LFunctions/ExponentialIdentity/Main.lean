import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialIdentity.InertCase
set_option autoImplicit false
open NumberField Complex
noncomputable section
open ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.expId_holds : ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.ExpId := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.ExpId
  intro k _ _ k' L K _ _ hS T gc Tw n R r i v c t hv hb g u hu
  by_cases hs : (places k).split v
  · exact ArtinGaloisProofs.LocalFactorExponentialIdentity.split_case T gc Tw n R i v c.2.1 t hv hs hb g u hu
  · exact ArtinGaloisProofs.LocalFactorExponentialIdentity.inert_case T gc Tw n R i v c.2.1 t hv hs hb g u hu
