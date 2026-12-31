import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.Conclusion
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime ArtinGaloisProofs.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem ArtinGalois.Fam.DescentMinimalPrime.n_join_holds : ArtinGalois.Fam.DescentMinimalPrime.N_join := by
  unfold ArtinGalois.Fam.DescentMinimalPrime.N_join
  intro hPD hPT hPO hPOp
  unfold ArtinGalois.Fam.FamilyInductionStep.DescentComponentTheorem ArtinGalois.Fam.FamilyInductionStep.DescComp2
  intro hLS h63u hLE h63 _ hUp hIns hO hS hTow hT hdesc hform h130 _ _ _ hSP B D c A φ0 hA K1 K2 _ _ h1 h12 h2 l hl
    hcyc hsol φ1 φ2 hφ1 hφ2 hbc hcoef hroot 𝔊2 hcan2 T2 x2 hT2 descentField2 𝔊1 hcan1
  have h61 := hUp.occurringPointsClosed₂
  have hsol1 : Sol K1 D.K := ArtinGaloisProofs.FamilyInductionStep.sol_step hcyc hsol
  obtain ⟨hyp455, -, -⟩ := h130 B D A c φ0 hA K1 h1 (h12.trans h2) hsol1
  obtain ⟨hyp456, -, -⟩ := h130 B D A c φ0 hA K2 (h1.trans h12) h2 hsol
  have hreach : Reach K1 K2 := Relation.ReflTransGen.single ⟨l, hcyc⟩
  have hroot2 := ArtinGaloisProofs.FamilyInductionStep.root_step c K1 K2 h12 h2 hroot
  have hcoef2 := ArtinGaloisProofs.FamilyInductionStep.coef_step hIns hTow hSP c A K1 K2 h1 h12 h2 hreach φ1 φ2 hφ1 hbc hcoef
  obtain ⟨H, C, hCl, hC0, -⟩ := hUp.spec B _ c 𝔊1 hyp455 hcan1
  subst hCl
  obtain ⟨H2, C2, hCl2, hC20, -⟩ := hUp.spec B _ c 𝔊2 hyp456 hcan2
  subst hCl2
  obtain ⟨-, ⟨lm, lsurj, hlm⟩, -⟩ := hS B (D.sub K1 h1 (h12.trans h2)) c
  obtain ⟨-, ⟨lm2, lsurj2, hlm2⟩, -⟩ := hS B (D.sub K2 (h1.trans h12) h2) c
  obtain ⟨L, hLν⟩ := hLS B D K1 K2 h1 h12 h2 l hcyc
  have hContainsBadPlacesAbove : ContainsBadPlacesAbove (D.sub K1 h1 (h12.trans h2)) (D.sub K2 (h1.trans h12) h2) :=
    fun v' v hov hv => (ArtinGaloisProofs.FamilyInductionBase.eq_of_over_same_field hov) ▸ hv
  obtain ⟨τ, τT, hτ⟩ := hT B _ _ c L hContainsBadPlacesAbove
  have hτ' : IsBaseChangeHeckeMap L τ τT := hτ
  exact tail2 (h1 := h1) (h12 := h12) (h2 := h2) hPD hPT hPO hPOp hUp hIns hO hS hTow hT hdesc hform h130 h63u hLE hLS
    hSP h63 A φ0 hA l hl hcyc hsol hsol1 hyp456 φ1 φ2 hφ1 hφ2 hbc hcoef hroot C hC0 C2 hC20 hcan2 T2 x2 hT2 descentField2 lm lsurj hlm
    lm2 lsurj2 hlm2 L hLν τ τT hτ'
