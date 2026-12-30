import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystemTheorems
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.FamilyBaseChangeExistence
open ArtinGalois.Fam ArtinGalois.ReciprocityTheoremAssembly
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

section places
variable {K K' : Fld} [NumberField K] [NumberField K']

theorem natCast_mem {w : RamanujanSelberg.Pl K'} {v : RamanujanSelberg.Pl K} (h : PlaceLiesAbove w v) (n : ℕ) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ (n : 𝓞 K') ∈ w.asIdeal := by
  obtain ⟨P, -, h1, h2⟩ := h
  rw [← h1, ← h2, Ideal.mem_comap, Ideal.mem_comap, map_natCast, map_natCast]

end places

variable {B : Base}

theorem containsBadPlacesAbove_of_above_p {D D' : Datum B} (h : D.S0p) : ContainsBadPlacesAbove D D' := by
  intro v' v hov hv
  exact D'.hS0 v' ((natCast_mem hov B.p).1 ((h v).1 hv))

variable [CanP]

theorem hasU_of_familyThroughAnchor {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ) : HasLevelFixedVector D φ :=
  𝓕.anc.2.1.1.2.2.2.2.1

theorem unr {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ) :
    ∀ w, ¬ D.LiesAbovePlaceSet₂ D.S0 w → ArtinGalois.Aut.Unr w φ := by
  intro w hw
  refine 𝓕.anc.2.1.1.2.2.2.1 w fun ⟨v, hv, ho⟩ => hw ⟨v, ?_, ho⟩
  rcases hv with hv | hv
  · exact hv
  · simp [Datum.AuxiliaryPlaceSet₂] at hv

def PSeedBC : Prop := ∀ [CanP] (B : Base) (Δ : FamilySystemData B) (D D' : Datum B) (A : F0 D) (A' : F0 D') (_ : DatumLiesOver D D') (c : Coef B)
  φ φ' (𝔊 : Loci D c) (𝔊' : Loci D' c) (_ : FamilyThroughAnchor 𝔊 φ) (_ : FamilyThroughAnchor 𝔊' φ'), FIn → BelongsToGroundField Δ A → BelongsToGroundField Δ A' →
  ArtinGalois.Fam.Seed A c φ → ArtinGalois.Fam.Seed A' c φ' → IsCuspidalBaseChange₃ φ φ'

def PUniqH : Prop := ∀ [CanP] (B : Base) (Δ : FamilySystemData B) (D D' : Datum B) (A : F0 D) (A' : F0 D') (L : DatumLiesOver D D') (c : Coef B)
  φ φ' (𝔊 : Loci D c) (𝔊' : Loci D' c) (𝓕 : FamilyThroughAnchor 𝔊 φ) (𝓕' : FamilyThroughAnchor 𝔊' φ'), FIn → BelongsToGroundField Δ A → BelongsToGroundField Δ A' →
  ArtinGalois.Fam.Seed A c φ → ArtinGalois.Fam.Seed A' c φ' → ∀ t₀ t : 𝓕'.TT →+* 𝓕.TT, IsFamilyBaseChangeMap 𝓕' 𝓕 L t₀ →
  (∀ s, t (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) _ s) = t₀ (algebraMap _ _ s)) →
  ∀ Z : Set (RamanujanSelberg.Pl D.K), Z.Finite → (∀ w' w, w ∉ Z → PlaceLiesAbove w' w → (𝓕'.FamilyHeckePolynomial fun _ => w').map t = (𝓕'.FamilyHeckePolynomial fun _ => w').map t₀) →
    t = t₀

def BasePointCompatible : Prop := ∀ [CanP] (B : Base) (Δ : FamilySystemData B) (D D' : Datum B) (A : F0 D) (A' : F0 D') (L : DatumLiesOver D D') (c : Coef B)
  φ φ' (𝔊 : Loci D c) (𝔊' : Loci D' c) (𝓕 : FamilyThroughAnchor 𝔊 φ) (𝓕' : FamilyThroughAnchor 𝔊' φ'), FIn → BelongsToGroundField Δ A → BelongsToGroundField Δ A' →
  ArtinGalois.Fam.Seed A c φ → ArtinGalois.Fam.Seed A' c φ' → ∀ t₀ t : 𝓕'.TT →+* 𝓕.TT, IsFamilyBaseChangeMap 𝓕' 𝓕 L t₀ →
  (∀ s, t (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) _ s) = t₀ (algebraMap _ _ s)) →
  ∀ Z : Set (RamanujanSelberg.Pl D.K), Z.Finite → (∀ w' w, w ∉ Z → PlaceLiesAbove w' w → (𝓕'.FamilyHeckePolynomial fun _ => w').map t = (𝓕'.FamilyHeckePolynomial fun _ => w').map t₀) →
    ∀ x, 𝓕.LiesOverAnchor x → 𝓕'.LiesOverAnchor (x.comp t)

end ArtinGaloisProofs.FamilyBaseChangeExistence
