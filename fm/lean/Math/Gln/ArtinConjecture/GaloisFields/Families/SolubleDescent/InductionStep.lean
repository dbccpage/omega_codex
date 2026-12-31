import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.AbstractStatement
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.PrimeDegreeStep
set_option autoImplicit false

theorem ArtinGalois.Fam.FamilyInductionStep.n_join3_holds : ArtinGalois.Fam.FamilyInductionStep.PrimeDegreeStepOfAbstractParts := by
  unfold ArtinGalois.Fam.FamilyInductionStep.PrimeDegreeStepOfAbstractParts ArtinGalois.Fam.InductionStepImplication
  intro hF10 hGL hLS hSP h63u hLE hGT hDC _ hUp hIns hO hS hTow hT hdesc hform h130
  unfold ArtinGalois.Fam.FamilyInductionStep ArtinGalois.Fam.AllF
  intro B D c 𝔊 φ0 𝓕 A hA K1 K2 _ _ h1 h12 h2 l hl hcyc hsol hIH
  exact ArtinGaloisProofs.FamilyInductionStep.subfieldDescentAt_of_cyclic_step hUp hIns hO hS hTow hT hdesc hform h130 hF10 hGL hLS hSP h63u hLE hGT hDC 𝓕 A hA K1 K2 h1 h12
    h2 l hl hcyc hsol hIH
