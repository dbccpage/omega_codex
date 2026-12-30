import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.MinusCharacter.GlobalCharacter
set_option autoImplicit false

theorem ArtinGalois.AutomorphyLiftingGlobalData.globMinus_holds : ArtinGalois.AutomorphyLiftingGlobalData.GlobMinus := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.GlobMinus
  intro p _ p2 F E K _ hFE hEK hnE c₀ hc c₀F c₀E hall hn hpK T hT
  exact ArtinGaloisProofs.GlobalMinusCharacter.main p p2 F E K hFE hEK hnE c₀ hc c₀F c₀E hall hn hpK T hT
