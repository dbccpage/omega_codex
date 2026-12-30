import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FromHypotheses
import Gln.ArtinConjecture.GaloisFields.Assembly.HidaFamilies.HypothesisFreePart
import Gln.ArtinConjecture.GaloisFields.Assembly.HidaFamilies.SecondConclusion
import Gln.ArtinConjecture.GaloisFields.Assembly.HidaFamilies.FirstComposition
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.Frobenius
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Main
import Gln.ArtinConjecture.GaloisFields.Families.DatumExistence.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.AboveP
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.CharacterWeilDeligne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.PlaceEnumeration
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.StrongMultiplicityOne

set_option autoImplicit false
noncomputable section

theorem ArtinGalois.Fam.FPart.upOf_holds : ArtinGalois.Fam.FPart.UpOf := by
  unfold ArtinGalois.Fam.FPart.UpOf
  intro _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

theorem ArtinGalois.Fam.FPart.familyTheoremsOfFirstConclusion_holds : ArtinGalois.Fam.FPart.FamilyTheoremsOfFirstConclusion := by
  unfold ArtinGalois.Fam.FPart.FamilyTheoremsOfFirstConclusion
  intro hOut1 hUp hTr hI hUn hPar
  letI : ArtinGalois.Fam.CanP := ArtinSoluble.Main.trueLoci
  have hP : ArtinGalois.Fam.DescentLocalParameters.InducedLocalGlobalCompatAboveP :=
    ArtinGalois.Fam.CompatibilityAboveP.n_join_holds ArtinGalois.Fam.CompatibilityAboveP.weilDeligneOfCharacter_holds ArtinGalois.Fam.CompatibilityAboveP.plcEnum_holds
  have h0 : ArtinGalois.Fam.ComplexFreeFamilyTheorems := ArtinGalois.Fam.FAsmB.basicConclusionOfAutomorphicInputs_holds hPar hI
  have h1 : ArtinGalois.Fam.AnchorRecognitionFamilyTheorems := hOut1 hP hUn hPar hUp hI h0
  obtain ⟨h2, hB⟩ := ArtinGalois.Fam.FamilyAssemblyConclusions.familySecondConclusion_holds hUp hTr hI h0 h1
  have hF := (ArtinGalois.Fam.FamilyFirstComposition.xFrob_holds ArtinGalois.Fam.n_ApiFake_holds ArtinGalois.Fam.F8_cen.n_Frob_holds hUp hI h0.coefficientRingProperties₂ h0.weightRingProperties₂).2
  have h11 : ArtinGalois.Fam.ToralCuspidalBaseChange := ArtinGalois.Fam.toralBaseChangeOfLocalCorrespondence_holds hI.l3a hI.bc hI.iso hI.loc hI.smo ArtinGalois.BEnd.strongMultiplicityOne_holds hI.llc hI.lev
  exact
    { out0 := h0, out1 := h1, out2 := h2, fixedComponentBaseChange := hB, frob := hF
      partF :=
        { complexes := hUp.ex
          f0_join := ArtinGalois.Fam.f0_join_holds
          f8_0 := h1.f8_0, f8_1 := h1.f8_1, f8_2a := h1.f8_2a, f8_2b := h1.f8_2b, f8_2c := h1.f8_2c
          f9_1 := h1.f9_1, f9_2a := h1.f9_2a, f9_2b := h1.f9_2b
          f10_0 := h0.f10_0, f10_1 := h1.f10_1, f10_2 := h0.f10_2, f10_3 := h1.f10_3, f10_4 := h1.f10_4
          f11_1 := h2.f11_1, f11_slice := h2.slice, f11_2a := h2.f11_2a, f11_2b := h2.f11_2b
          f12_0 := h2.f12_0, f12_1a := h2.f12_1a, cyclicDescentOfFixedComponent := h2.cyclicDescentOfFixedComponent
          f13_0 := h0.f13_0, f13_1 := h1.f13_1
          f1_1 := h11, f2_1 := hUp.f21, f2_2 := hUp.f22
          f12_seed := h0.seed, f12_3 := h2.f12_3
          up := hUp } }
