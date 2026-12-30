import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.Selection
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section

set_option maxHeartbeats 800000

theorem ArtinGalois.Fam.F12_one.nonvanishingAtFiniteOrderPoint_holds : ArtinGalois.Fam.F12_one.NonvanishingAtFiniteOrderPoint := by
  unfold ArtinGalois.Fam.F12_one.NonvanishingAtFiniteOrderPoint ArtinGalois.Fam.ForallCyclicExtensionSetting
  intro _ hU hO hS hD hF h0 B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl Q _ hcp hQP e he
  unfold ArtinGalois.Fam.CyclicGeneratorAction ArtinGalois.Fam.ForallCyclicExtensionSetting at h0
  obtain ⟨-, -, h3⟩ := h0 B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc
  obtain ⟨⟨hnz, m, e', e1, -, hdiag⟩, hcomp⟩ := h3 hspl
  haveI := hnz
  exact ArtinGaloisProofs.FiniteOrderPointSelection.main hU hO hS hD hF Y a 𝓕' t0 hbc (ArtinGaloisProofs.FiniteOrderPointSelection.surjective_sm_of_diag Y.L c e' e1 hdiag) Q (hcomp Q hcp)
    hQP e he
