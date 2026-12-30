import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.Coboundary
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.PrimesBelow
set_option autoImplicit false
open scoped NumberField Pointwise
open CharactersWithLocalConditions IsDedekindDomain NumberField

noncomputable section
namespace ArtinGaloisProofs.DihedralFieldConstruction

section
variable {k₀ K : Fld} {ω : G → ℤ} {p : ℕ} [Fact p.Prime]
  (hK : ∀ g, g ∈ Gal K ↔ g ∈ Gal k₀ ∧ ω g = 1)
  (hω : ∀ a ∈ Gal k₀, ∀ b ∈ Gal k₀, ω (a * b) = ω a * ω b)
  (hv : ∀ a ∈ Gal k₀, ω a = 1 ∨ ω a = -1)

open Classical in
def CharacterExtendByZero₂ (ξ : Gal K →* Multiplicative (ZMod p)) (g : G) : ZMod p :=
  if h : g ∈ Gal K then Multiplicative.toAdd (ξ ⟨g, h⟩) else 0

def OmegaIsotypicPart (ω : G → ℤ) (s : G) (ξ : Gal K →* Multiplicative (ZMod p)) (g : G) : ZMod p :=
  CharacterExtendByZero₂ ξ g + ((ω s : ℤ) : ZMod p) * CharacterExtendByZero₂ ξ (s * g * s⁻¹)

def cc (ω : G → ℤ) (s : G) (ξ : Gal K →* Multiplicative (ZMod p)) : G → ZMod p := ext ω s (OmegaIsotypicPart ω s ξ)

lemma Xi_of (ξ : Gal K →* Multiplicative (ZMod p)) {g : G} (h : g ∈ Gal K) :
    CharacterExtendByZero₂ ξ g = Multiplicative.toAdd (ξ ⟨g, h⟩) := by simp [CharacterExtendByZero₂, h]

lemma Xi_mul (ξ : Gal K →* Multiplicative (ZMod p)) {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) :
    CharacterExtendByZero₂ ξ (a * b) = CharacterExtendByZero₂ ξ a + CharacterExtendByZero₂ ξ b := by
  rw [Xi_of ξ ha, Xi_of ξ hb, Xi_of ξ (mul_mem ha hb)]
  have : (⟨a * b, mul_mem ha hb⟩ : Gal K) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [this, map_mul, toAdd_mul]

include hK hω hv in
lemma conj_mem {s g : G} (hs : s ∈ Gal k₀) (hg : g ∈ Gal K) : s * g * s⁻¹ ∈ Gal K := by
  obtain ⟨hg0, hg1⟩ := (hK g).1 hg
  have hsi := inv_mem hs
  refine (hK _).2 ⟨mul_mem (mul_mem hs hg0) hsi, ?_⟩
  have h1 : ω (s * s⁻¹) = 1 := by
    rw [mul_inv_cancel]
    have := hω 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    rcases hv 1 (one_mem _) with e | e
    · exact e
    · rw [e] at this; norm_num at this
  rw [hω _ (mul_mem hs hg0) _ hsi, hω _ hs _ hg0, hg1, mul_one, ← hω _ hs _ hsi, h1]

include hK hω hv in
lemma Xi_conj (ξ : Gal K →* Multiplicative (ZMod p)) {t g : G} (ht : t ∈ Gal K) (hg : g ∈ Gal K) :
    CharacterExtendByZero₂ ξ (t * g * t⁻¹) = CharacterExtendByZero₂ ξ g := by
  have h1 := Xi_mul ξ (mul_mem ht hg) (inv_mem ht)
  have h2 := Xi_mul ξ ht hg
  have h3 := Xi_mul ξ ht (inv_mem ht)
  have h4 : CharacterExtendByZero₂ ξ (t * t⁻¹) = 0 := by
    rw [mul_inv_cancel, Xi_of ξ (one_mem _)]
    have e : ((⟨1, one_mem _⟩ : Gal K)) = 1 := rfl
    rw [e, map_one, toAdd_one]
  rw [h1, h2]
  linear_combination h3.symm.trans h4

include hK hω hv in
theorem cc_mul_eq_add_mul (hp : p ≠ 2) (ξ : Gal K →* Multiplicative (ZMod p)) {s : G} (hs : s ∈ Gal k₀)
    (hs1 : ω s = -1 ∨ ∀ a ∈ Gal k₀, ω a = 1) :
    ∀ a ∈ Gal k₀, ∀ b ∈ Gal k₀, cc ω s ξ (a * b) = cc ω s ξ a + ((ω a : ℤ) : ZMod p) * cc ω s ξ b := by
  have hsK : s * s ∈ Gal K := (hK _).2 ⟨mul_mem hs hs, by
    rw [hω s hs s hs]; rcases hv s hs with e | e <;> rw [e] <;> norm_num⟩
  have hω2 : ((ω s : ℤ) : ZMod p) * ((ω s : ℤ) : ZMod p) = 1 := by
    rcases hv s hs with e | e <;> rw [e] <;> push_cast <;> ring
  refine ext_mul_eq_add_mul hp (Gal k₀) ω s (OmegaIsotypicPart ω s ξ) hω hv hs hs1 (fun a ha b hb h1 h2 => ?_) (fun h hh h1 => ?_)
  · have haK := (hK a).2 ⟨ha, h1⟩
    have hbK := (hK b).2 ⟨hb, h2⟩
    unfold OmegaIsotypicPart
    rw [Xi_mul ξ haK hbK, show s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) by group,
      Xi_mul ξ (conj_mem hK hω hv hs haK) (conj_mem hK hω hv hs hbK)]
    ring
  · have hhK := (hK h).2 ⟨hh, h1⟩
    unfold OmegaIsotypicPart
    have e : s * (s * h * s⁻¹) * s⁻¹ = (s * s) * h * (s * s)⁻¹ := by group
    rw [e, Xi_conj hK hω hv ξ hsK hhK]
    linear_combination -(CharacterExtendByZero₂ ξ (s * h * s⁻¹)) * hω2

lemma cc_of (ξ : Gal K →* Multiplicative (ZMod p)) {s g : G} (h : ω g = 1) :
    cc ω s ξ g = CharacterExtendByZero₂ ξ g + ((ω s : ℤ) : ZMod p) * CharacterExtendByZero₂ ξ (s * g * s⁻¹) := by
  simp [cc, ext, h, OmegaIsotypicPart]
end
end ArtinGaloisProofs.DihedralFieldConstruction
