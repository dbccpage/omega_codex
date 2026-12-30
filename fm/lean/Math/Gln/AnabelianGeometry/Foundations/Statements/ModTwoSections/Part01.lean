import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ModTwoSections

abbrev Z2 : Type := ZMod 2

section
variable {G : Type} [Group G] [TopologicalSpace G] (I : Set G) {J : Type} (n φ : J → G)

def IsSmoothCharacterTrivialOn (e : G → Z2) : Prop := (∀ g h, e (g * h) = e g + e h) ∧ IsOpen {g | e g = 0} ∧ ∀ i ∈ I, e i = 0

def IsCharacterVanishingOnFamily (e : G → Z2) : Prop := IsSmoothCharacterTrivialOn I e ∧ ∀ j, e (n j) = 0

def Z0 (e : G → Z2) : Prop := IsSmoothCharacterTrivialOn I e ∧ ∀ j, e (φ j) = 0

def IsIndependentCharacterPair (a : G → Bool → Z2) : Prop := ∀ c : Bool → Z2, (∀ g, ∑ b, c b * a g b = 0) → c = 0

def IsPairCompatibleCharacter (a : G → Bool → Z2) (e : G → Z2) : Prop := IsSmoothCharacterTrivialOn I e ∧ ∀ j, (a (φ j) = 0 → e (φ j) = 0) ∧
  ∀ j', a (φ j) ≠ 0 → (∀ r, IsCharacterVanishingOnFamily I n r → r (φ j) = r (φ j')) → e (n j) = e (n j')

def ModTwoCharacterCriterion : Prop := (∀ e, IsCharacterVanishingOnFamily I n e → Z0 I φ e → e = 0) ∧
  (∀ (a : G → Bool → Z2) (v : Bool → Z2) (e : G → Z2), (∀ b, IsCharacterVanishingOnFamily I n (a · b)) → IsIndependentCharacterPair a → v ≠ 0 → IsPairCompatibleCharacter I n φ a e →
    ((∀ j, a (φ j) = v → e (φ j) = 0) → IsCharacterVanishingOnFamily I n e) ∧
      ∀ e', Z0 I φ e' → (∀ j, a (φ j) = v → e' (n j) = e (φ j)) → IsCharacterVanishingOnFamily I n e') ∧
  ∀ e', Z0 I φ e' → (∀ e, Z0 I φ e → e = 0 ∨ e' = 0 ∨ e = e') ∧
    ∀ r e, IsCharacterVanishingOnFamily I n r → IsCharacterVanishingOnFamily I n e → r ≠ 0 → (∀ j, r (φ j) ≠ 0 → e' (n j) = e (φ j)) → IsCharacterVanishingOnFamily I n e'

end

end ModTwoSections
end G
end PadicSections
