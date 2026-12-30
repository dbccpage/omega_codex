import Gln.ArtinConjecture.GaloisFields.Families.GroundFieldChange.BaseChangeData
import Gln.ArtinConjecture.GaloisFields.Families.GroundFieldChange.UnramifiedAgreement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.FamilyBaseChangeExistence
open ArtinGalois.Fam ArtinGalois.ReciprocityTheoremAssembly

theorem agree_TT {A TT T : Type} [CommRing A] [CommRing TT] [IsDomain TT] [CommRing T] [IsDomain T] (ι : A →+* TT)
    (a : A) (hbij : Function.Bijective (Localization.awayMap ι a)) (ha0 : ι a ≠ 0) (t t₀ : TT →+* T)
    (h : ∀ r, t (ι r) = t₀ (ι r)) (hta : t (ι a) ≠ 0) : t = t₀ := by
  refine RingHom.ext fun b => ?_
  obtain ⟨z, hz⟩ := hbij.2 (algebraMap TT (Localization.Away (ι a)) b)
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) z
  obtain ⟨k, hk⟩ := s.2
  have hinj : Function.Injective (algebraMap TT (Localization.Away (ι a))) :=
    IsLocalization.injective (Localization.Away (ι a)) (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  have e : ι r = b * ι s := by
    unfold Localization.awayMap IsLocalization.Away.map at hz
    rw [IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hz
    exact hinj hz
  have hs : t (ι s) = t₀ (ι s) := h s
  have hs0 : t (ι s) ≠ 0 := by rw [← hk, map_pow, map_pow]; exact pow_ne_zero _ hta
  have e1 := congrArg t e
  have e2 := congrArg t₀ e
  rw [map_mul] at e1 e2
  rw [h r, e2, ← hs] at e1
  exact (mul_right_cancel₀ hs0 e1).symm

theorem uniq_of (hA : BasePointCompatible) : PUniqH := by
  intro _ B Δ D D' A A' L c φ φ' 𝔊 𝔊' 𝓕 𝓕' fi hg hg' hs hs' t₀ t ht₀ hts Z hZ hH
  have ho : 𝓕.χ0.IsOrigin := (((fi.familyAxis B D A c φ hs).2 𝔊 𝓕.can).2 𝓕).1
  obtain ⟨x, hx, -⟩ := (fi.familyGermAtOrigin₂ B D c 𝔊 φ 𝓕 ho).2.1
  have hy₀ : 𝓕'.LiesOverAnchor (x.comp t₀) := ht₀.2.2.1 x hx
  have hy : 𝓕'.LiesOverAnchor (x.comp t) := hA B Δ D D' A A' L c φ φ' 𝔊 𝔊' 𝓕 𝓕' fi hg hg' hs hs' t₀ t ht₀ hts Z hZ hH x hx
  have hN : IsNoetherianRing 𝓕.TT := by
    obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D c 𝔊 𝓕.ok.1 𝓕.can
    exact ((fi.familyThroughAnchorTheorems₂ B D c H C 𝓕.can h0).2 φ 𝓕).2.1.1.1
  obtain ⟨H, C, rfl, h0, -⟩ := fi.up.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  obtain ⟨hP, hK, -, -, hG, -⟩ := (fi.familyThroughAnchorTheorems₂ B D' c H C 𝓕'.can h0).2 φ' 𝓕'
  obtain ⟨-, -, -, -, -, -, ⟨J, -, -, hJ, het⟩, -⟩ := hP
  obtain ⟨a, haJ, ha⟩ := (hJ _ 𝓕'.x0).1 hG
  have hbij := hK.2 J hJ a haJ
  haveI := het a haJ
  have hxa : x (t (algebraMap 𝓕'.A 𝓕'.TT a)) ≠ 0 := by
    have := RingHom.congr_fun hy a
    simp only [RingHom.comp_apply] at this
    rw [this]; exact ha
  have hA' := agree (S := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) a (t.comp (algebraMap 𝓕'.A 𝓕'.TT)) (t₀.comp (algebraMap 𝓕'.A 𝓕'.TT))
    (fun s => hts s) x (fun b => by
      have := RingHom.congr_fun (hy.trans hy₀.symm) b
      simpa only [RingHom.comp_apply] using this) hxa
  refine agree_TT (algebraMap 𝓕'.A 𝓕'.TT) a hbij (fun h0 => hxa (by rw [h0, map_zero, map_zero])) t t₀
    (fun r => RingHom.congr_fun hA' r) (fun h0 => hxa (by rw [h0, map_zero]))

end ArtinGaloisProofs.FamilyBaseChangeExistence
