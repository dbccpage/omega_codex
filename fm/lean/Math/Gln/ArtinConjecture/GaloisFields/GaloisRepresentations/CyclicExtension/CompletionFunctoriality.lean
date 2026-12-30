import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Functoriality
import Gln.ArtinConjecture.GaloisFields.Algebra.Derivations.AlgebraicTower
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.r14_t
open ArtinGalois.ReciprocityTheoremAssembly

theorem hat_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (𝔞 : Ideal A) [𝔞.IsPrime] (𝔟 : Ideal B) [𝔟.IsPrime] (𝔠 : Ideal C) [𝔠.IsPrime]
    (F : Hat 𝔞 →+* Hat 𝔟) (G : Hat 𝔟 →+* Hat 𝔠) (hF : IsHatMap f 𝔞 𝔟 F) (hG : IsHatMap g 𝔟 𝔠 G) :
    IsHatMap (g.comp f) 𝔞 𝔠 (G.comp F) := by
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h3, h4⟩ := hG
  refine ⟨inferInstance, fun a => ?_⟩
  simp [h2, h4]

theorem hat_ext {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] (f : A →+* B)
    (𝔞 : Ideal A) [𝔞.IsPrime] (𝔟 : Ideal B) [𝔟.IsPrime] (F F' : Hat 𝔞 →+* Hat 𝔟)
    (hF : IsHatMap f 𝔞 𝔟 F) (hF' : IsHatMap f 𝔞 𝔟 F') : F = F' := by
  have : IsNoetherianRing (Localization.AtPrime 𝔟) := IsLocalization.isNoetherianRing 𝔟.primeCompl _ inferInstance
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨h3, h4⟩ := hF'
  exact ArtinGaloisProofs.LocalCompletionUniversal.ext_hom 𝔞 F F' fun a => (h2 a).trans (h4 a).symm

theorem hat_exists {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] (f : A →+* B)
    (𝔞 : Ideal A) [𝔞.IsPrime] (𝔟 : Ideal B) [𝔟.IsPrime] (h : 𝔞 = 𝔟.comap f) :
    ∃ F : Hat 𝔞 →+* Hat 𝔟, IsHatMap f 𝔞 𝔟 F := by
  subst h
  obtain ⟨F, hF, -⟩ := ArtinGaloisProofs.LocalCompletionUniversal.functorial 𝔟 f
  exact ⟨F, hF⟩

theorem hat_id {A : Type} [CommRing A] (𝔞 : Ideal A) [𝔞.IsPrime] : IsHatMap (RingHom.id A) 𝔞 𝔞 (RingHom.id _) :=
  ⟨inferInstance, fun _ => rfl⟩

theorem hat_equiv {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] (g : A ≃+* B)
    (𝔞 : Ideal A) [𝔞.IsPrime] (𝔟 : Ideal B) [𝔟.IsPrime] (h : 𝔞 = 𝔟.comap g.toRingHom) :
    ∃ ι : Hat 𝔞 ≃+* Hat 𝔟, IsHatMap g.toRingHom 𝔞 𝔟 ι.toRingHom ∧ IsHatMap g.symm.toRingHom 𝔟 𝔞 ι.symm.toRingHom := by
  have h' : 𝔟 = 𝔞.comap g.symm.toRingHom := by
    rw [h, Ideal.comap_comap]; ext x; simp
  obtain ⟨F, hF⟩ := hat_exists g.toRingHom 𝔞 𝔟 h
  obtain ⟨G, hG⟩ := hat_exists g.symm.toRingHom 𝔟 𝔞 h'
  have e1 : G.comp F = RingHom.id _ := by
    have := hat_comp _ _ _ _ _ F G hF hG
    have e : g.symm.toRingHom.comp g.toRingHom = RingHom.id A := by ext x; simp
    rw [e] at this
    exact hat_ext _ _ _ _ _ this (hat_id 𝔞)
  have e2 : F.comp G = RingHom.id _ := by
    have := hat_comp _ _ _ _ _ G F hG hF
    have e : g.toRingHom.comp g.symm.toRingHom = RingHom.id B := by ext x; simp
    rw [e] at this
    exact hat_ext _ _ _ _ _ this (hat_id 𝔟)
  let ι : Hat 𝔞 ≃+* Hat 𝔟 := RingEquiv.ofRingHom F G e2 e1
  exact ⟨ι, hF, hG⟩

end ArtinGaloisProofs.r14_t
