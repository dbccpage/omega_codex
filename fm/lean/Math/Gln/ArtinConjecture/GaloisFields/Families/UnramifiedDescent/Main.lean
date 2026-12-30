import Gln.ArtinConjecture.GaloisFields.Families.UnramifiedDescent.InvariantDescent
set_option autoImplicit false
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts

theorem ArtinGalois.Fam.CyclicDescentUnramified.pUnr_holds : ArtinGalois.Fam.CyclicDescentUnramified.DescentUnramified := ArtinGaloisProofs.CyclicDescentUnramified.cyclic_descent_unramified

theorem ArtinGalois.Fam.CyclicDescentUnramified.n_join_holds : ArtinGalois.Fam.CyclicDescentUnramified.N_join := by
  intro h2 h3
  unfold DescentBaseChangeMap ForallCyclicExtensionSetting
  intro _ hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQa hgQ S h hq hS hf
    χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ
  have hu := ArtinGaloisProofs.CyclicDescentUnramified.cyclic_descent_unramified hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQa hgQ
    S h hq hS hf χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ
  obtain ⟨nn, hnn, hok, hanc1, hnnv, hfam⟩ := h2 hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q
    hg hQ hQa hgQ S h hq hS hf χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ
  refine ⟨nn, hnn, hok, hanc1, hnnv, hu, fun 𝔊1 hc => ⟨hfam 𝔊1 hc, fun 𝓕 => ?_⟩⟩
  exact h3 hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQa hgQ S h hq hS hf
    χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ hu nn hnn hok hanc1 hnnv 𝔊1 hc 𝓕
