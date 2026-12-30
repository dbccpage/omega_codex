import Gln.ArtinConjecture.GaloisFields.Families.GaloisInvariance.Approximants
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem ArtinGalois.Fam.SubfieldDescentStep.gamTriv_holds : ArtinGalois.Fam.SubfieldDescentStep.GamTriv := by
  unfold ArtinGalois.Fam.SubfieldDescentStep.GamTriv
  intro _ hUp hIns hO hS hTow hT hdesc hform h130 h63u hLE B D c A φ0 hA K1 K2 _ _ h1 h12 h2 l hl hcyc hsol
    φ1 φ2 hφ1 hφ2 hbc 𝔊2 hcan T x hT2 g hg hg'
  have h1p := ArtinGaloisProofs.DescentGaloisAction.part1 hUp hIns hS hTow h130 h63u A hA h1 h12 h2 hcyc hsol hφ1 hbc 𝔊2 hcan T x hT2 hg
  refine ⟨h1p, ?_⟩
  intro H C hCl hC χ x' Fs hμ hsimp hlim hunr
  have hgK := ArtinGaloisProofs.DescentGaloisAction.galK_sub_of_mem_gal D h1 h12 h2 hcyc hg
  have hinv : InvAt g (x'.comp T.π) := fun t t' hr => by
    show x' (T.π t') = x' (T.π t)
    rw [h1p t t' hr]
  exact ArtinGaloisProofs.DescentGaloisAction.part2 hUp hS C hC hgK (ArtinGaloisProofs.DescentGaloisAction.gal_E D h1 hg) hinv Fs hμ hsimp hlim
