import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.Approximants
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main
set_option autoImplicit false

theorem ArtinGalois.ZApU.apprExU_holds : ArtinGalois.ZApU.ApprExU := by
  unfold ArtinGalois.ZApU.ApprExU
  intro _ h hI J D c A 𝔊 φ0 𝓕 a b Sl Bz _ _ _ _ _ χ x hx
  obtain ⟨H, C, hEq, hC, -⟩ := h.spec J D c 𝔊 𝓕.ok.1 𝓕.can
  subst hEq
  obtain ⟨hP, -, -, -, -⟩ := ArtinGaloisProofs.AnchorFamilyExistence.familyThroughAnchor_properties h hI ArtinGalois.Fam.coefficientRingProperties_holds
    (ArtinGalois.Fam.weightRingImplication_holds ArtinGalois.Fam.coefficientRingProperties_holds) C hC φ0 𝓕
  obtain ⟨-, -, -, -, -, -, -, -, happ, -⟩ := id hP
  obtain ⟨Fs, hl, hinv⟩ := (happ χ (x.comp (algebraMap 𝓕.A 𝓕.TT)) hx).1
  exact ⟨Fs, hx, hl, hinv.mono fun n hn => hn.2⟩
