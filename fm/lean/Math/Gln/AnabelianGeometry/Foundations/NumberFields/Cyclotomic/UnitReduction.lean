import Mathlib

namespace PadicSections
namespace G.PrimitiveCharacterLevel

def red (l n₀ n : ℕ) (h : n₀ ≤ n) : (ZMod (l ^ n))ˣ →* (ZMod (l ^ n₀))ˣ :=
  Units.map (ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ n₀))).toMonoidHom

def prim {D : Type} [CommGroup D] (l n : ℕ) (κ : (ZMod (l ^ n))ˣ →* D) : Prop :=
  ∃ x : (ZMod (l ^ n))ˣ, ((x : ZMod (l ^ n)).val : ℤ) ≡ 1 [ZMOD ((l ^ (n - 1) : ℕ) : ℤ)] ∧ κ x ≠ 1

end G.PrimitiveCharacterLevel

open G.PrimitiveCharacterLevel in
def ExtendsToEvenCharacter : Prop :=
  (∀ (l n : ℕ), l.Prime → [NeZero (l ^ n)] → ∀ (D : Type) [CommGroup D],
    (∀ d : D, ∃ e : D, e ^ Fintype.card (ZMod (l ^ n))ˣ = d) →
    ∀ (p : (ZMod (l ^ n))ˣ) (χ : Subgroup.zpowers p →* D),
      (∀ h : (-1 : (ZMod (l ^ n))ˣ) ∈ Subgroup.zpowers p, χ ⟨-1, h⟩ = 1) →
      ∃ κ : (ZMod (l ^ n))ˣ →* D, (∀ x : Subgroup.zpowers p, κ x = χ x) ∧ κ (-1) = 1) ∧
  (∀ (l n₀ n : ℕ) (hlt : n₀ < n), l.Prime → ∀ (D : Type) [CommGroup D]
      (κ₀ : (ZMod (l ^ n₀))ˣ →* D) (κ₁ : (ZMod (l ^ n))ˣ →* D),
      κ₀ (-1) = 1 → κ₁ (-1) ≠ 1 → prim l n κ₁ →
      (κ₁ / κ₀.comp (red l n₀ n hlt.le)) (-1) ≠ 1 ∧ prim l n (κ₁ / κ₀.comp (red l n₀ n hlt.le)))

end PadicSections
