import Gln.ArtinConjecture.GaloisFields.Families.DescentLevel.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentLevel
open ArtinGalois.Fam ArtinGalois.Fam.FixedComponentDescentParts ArtinGalois.Fam.CyclicDescentLevel
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

theorem join (q1 : DescentToralEverywhere₂) (q3 : QNonAb) : ArtinGalois.Fam.CyclicDescentLevel.N_join := by
  intro q2 q4
  unfold ArtinGalois.Fam.CyclicDescentUnramified.DescentAnchorLevel ForallCyclicExtensionSetting
  intro _ hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQa hgQ S h hq hS hf
    χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ
  obtain ⟨htor, hico⟩ := q1 hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQa hgQ
    S h hq hS hf χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ
  obtain ⟨nn, hnn, hle, hok, hdiv, hU⟩ := q2 hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q
    hg hQ hQa hgQ S h hq hS hf χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ htor hico
  have hna := q3 hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q hg hQ hQa hgQ
    S h hq hS hf χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ
  obtain ⟨χ, hold, hfin, hδ, hoh⟩ := q4 hyp B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hs hs' hΩ hbc hspl hk g Q
    hg hQ hQa hgQ S h hq hS hf χ' x' φ' hanc happ hQx hx' hint φ hinv hbcφ htor hico nn hnn hle hok hU
  have hA : Anchor χ φ := ⟨hinv, hold, hfin, hδ, hna, htor⟩
  refine ⟨nn, hnn, hok, ⟨χ, hA⟩, hdiv, fun 𝔊1 hc => ?_⟩
  obtain ⟨hUp, -, -, -, -, hAF, -⟩ := hyp
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B (D.lev S h hq nn hnn) c 𝔊1 hok hc
  have hgal : (D.lev S h hq nn hnn).IsGal := 𝓕0.ok.2
  have hic : ∀ w : RamanujanSelberg.Pl (D.lev S h hq nn hnn).K,
      (D.lev S h hq nn hnn).LiesAbovePlaceSet₂ (↑(D.lev S h hq nn hnn).S0 \ (D.lev S h hq nn hnn).P) w → IcO c w φ := by
    intro w hw ar ε r hL V hV U hUV i x z hx hz
    exact hf _ (hico w hw ar ε r hL V hV U hUV i x z hx hz)
  obtain ⟨𝓕, -⟩ := (hAF B _ c H C hc h0).1 χ φ hok hgal hA hoh hic
  exact ⟨𝓕⟩

end ArtinGaloisProofs.CyclicDescentLevel
