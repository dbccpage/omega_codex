import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.PartsStatement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.SelfConjugateForm
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts

theorem ArtinGalois.Fam.FixedComponentDescentParts.pFix_holds : ArtinGalois.Fam.FixedComponentDescentParts.AnchorFixedByGenerator := ArtinGaloisProofs.FixedAnchorSelfConjugate.fixed_anchor_selfConjugate

theorem ArtinGalois.Fam.FixedComponentDescentParts.n_join_holds : ArtinGalois.Fam.FixedComponentDescentParts.N_join := by
  intro h1 h2 h3 h4
  unfold FixedComponentDescentOfInputs
  intro _ hU hI hO hS hDn hF hT hdeg hL7 hlev h91 h92 h101 h120 h12a hdesc heul
  have hyp : Hyp := ⟨hU, hI, hO, hS, hDn, hF, hT, hdeg, hL7, hlev, h91, h92, h101, h120, h12a, hdesc, heul⟩
  intro B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQP hgQ S hS0 hq hSd hmu χ' x' φ'
    hanc happ hQx
  obtain ⟨hCu, hCj⟩ := h1 hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQP hgQ
    χ' x' φ' hanc happ hQx
  have hex : ∃ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ ∧ IsCuspidalBaseChange₃ φ φ' := by
    obtain ⟨k, hk'⟩ := hk
    subst hk'
    exact (hdesc B D D' A A' k Y).1 φ' hCu hanc.1 hCj
  obtain ⟨φ, hinv, hbcφ⟩ := hex
  refine ⟨⟨φ, hinv, hbcφ⟩, fun hint hsat => ?_⟩
  obtain ⟨nn, hnn, hok, hanc2, hsmall, hc, hfam⟩ := h2 hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc
    hspl hk g Q hg hQ hQP hgQ S hS0 hq hSd hmu χ' x' φ' hanc happ hQx hint hsat φ hinv hbcφ
  refine ⟨nn, hnn, φ, hbcφ, hok, hanc2, hc, fun 𝔊1 hcan => ⟨(hfam 𝔊1 hcan).1, fun 𝓕 => ?_⟩⟩
  obtain ⟨t, hH, hker, hfr, hpts⟩ := (hfam 𝔊1 hcan).2 𝓕
  refine ⟨t, hH, hker, hfr, fun w w' hpw hov htr => ?_⟩
  have hloc := h3 hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk χ' x' φ' hanc happ φ hinv hbcφ
    w w' hpw hov htr
  exact ⟨hloc, h4 hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQP hgQ S hS0 hq hSd
    hmu χ' x' φ' hanc happ hQx hint φ hinv hbcφ nn hnn hok hanc2 hsmall hc 𝔊1 hcan 𝓕 t hH hker hfr hpts w w' hpw hov
    htr hloc⟩
