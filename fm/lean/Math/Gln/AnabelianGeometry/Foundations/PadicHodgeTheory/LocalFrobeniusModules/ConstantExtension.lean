import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusCoinvariants
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.ApproximateEigenvector
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.SingleWord
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.CyclicTuples
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Coboundaries
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TranslationAction
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusMatrices
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.TeichmullerPowers

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) {κ' P' : Type} [Field κ'] [Field P'] [CharP P' p] [PerfectRing P' p]
  (ι' : P' →+* HahnSeries ℚ κ')

def IsConstantExtension₂ (e : κ →+* κ') (g : P →+* P') (W : WittFractionField p P →+* WittFractionField p P') : Prop :=
  (∀ x r, (ι' (g x)).coeff r = e ((ι x).coeff r)) ∧ ActsOnDigits p g W

def WordFamilyCondition (b c E : ℕ) {O I : Type} [CommRing O] (o : O →+* WittFractionField p P) (o' : O →+* WittFractionField p P') (z : P) (t : P')
    (β₀ : WittFractionField p P) (β : I → WittFractionField p P) (β' : I → WittFractionField p P') : Prop :=
  ∃ (κ₁ P₁ : Type) (_ : Field κ₁) (_ : CharP κ₁ p) (_ : PerfectRing κ₁ p) (_ : Field P₁) (_ : CharP P₁ p)
    (_ : PerfectRing P₁ p) (ι₁ : P₁ →+* HahnSeries ℚ κ₁)
    (κ₂ P₂ : Type) (_ : Field κ₂) (_ : CharP κ₂ p) (_ : PerfectRing κ₂ p) (_ : Field P₂) (_ : CharP P₂ p)
    (_ : PerfectRing P₂ p) (ι₂ : P₂ →+* HahnSeries ℚ κ₂)
    (e : κ →+* κ₁) (g : P →+* P₁) (W : WittFractionField p P →+* WittFractionField p P₁) (e' : κ' →+* κ₂) (g' : P' →+* P₂)
    (W' : WittFractionField p P' →+* WittFractionField p P₂), ∃ (g₀ : P) (G : Bool × P₁ × P₁ → P →+* P₁)
    (V : Bool × P₁ × P₁ → WittFractionField p P →+* WittFractionField p P₁) (β₁ : Bool × P₁ × P₁ → WittFractionField p P₂) (S : Set (Bool × P₁ × P₁)),
    IsCompletedPerfection p ι₁ ∧ IsCompletedPerfection p ι₂ ∧ Nat.card κ₁ = p ^ orderOf (p : ZMod (2 ^ b)) ∧
    IsConstantExtension₂ p ι ι₁ e g W ∧ IsConstantExtension₂ p ι' ι₂ e' g' W' ∧ g₀ ∈ LaurentFieldOfLevel p ι 0 ∧ vv ι g₀ = 1 ∧
    (∀ v, v ∈ S ↔ v.2.1 ^ 2 ^ b = 1 ∧ v.2.2 ^ 2 ^ b = 1 ∧ v.2.2 ≠ 1) ∧
    (∀ v ∈ S, (∀ x, vv ι₁ (G v x) = vv ι x) ∧ (∀ x, (ι x).support ⊆ {0} → G v x = g x) ∧
      ActsOnDigits p (G v) (V v) ∧ G v (if v.1 then z⁻¹ else -1 - z⁻¹) = (1 - v.2.1 / g g₀) / (v.2.2 - 1) ∧
      ∀ k : O, ∃ h, IsReducedFormConductorBound p ι₂ (g' t) 1 E (W' (o' k) * β₁ v) h) ∧
    ∀ (N : ℤ) (γ : I) (k k₀ : O) (m : Bool × P₁ × P₁ →₀ ℤ), (∀ v ∈ m.support, v ∈ S) →
      CongrModFrobeniusSubOneRegular p ι₁ N (W (o k * β γ)) (m.sum fun v n => (n : WittFractionField p P₁) * V v (o k₀ * β₀)) →
      CongrModFrobeniusSubOneRegular p ι₂ (N - c) (W' (o' k * β' γ)) (m.sum fun v n => (n : WittFractionField p P₂) * (W' (o' k₀) * β₁ v))

def ReducedFormConductorStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ P : Type) [Field κ] [CharP κ p] [PerfectRing κ p]
  [Field P] [CharP P p] [PerfectRing P p] (ι : P →+* HahnSeries ℚ κ), IsCompletedPerfection p ι →
  ∀ (κ' P' : Type) [Field κ'] [CharP κ' p] [PerfectRing κ' p]
  [Field P'] [CharP P' p] [PerfectRing P' p] (ι' : P' →+* HahnSeries ℚ κ'), IsCompletedPerfection p ι' →
  (∀ (f a e₀ c C C' : ℕ) (O I : Type) [CommRing O] (o : O →+* WittFractionField p P) (o' : O →+* WittFractionField p P') (z : P) (t : P')
    (β₀ : WittFractionField p P) (a' : I → P) (β : I → WittFractionField p P) (β' : I → WittFractionField p P'), p ≠ 2 → 1 ≤ f →
    Nat.card κ = p ^ a → (∀ i, p ^ i ≡ 1 [MOD 2 ^ e₀] → a ∣ i) → ι z = HahnSeries.single 1 1 →
    ι' t = HahnSeries.single 1 1 → (∃ ζ : P', IsPrimitiveRoot ζ (p ^ f - 1)) → IsFrobeniusFixedRing p f o → IsFrobeniusFixedRing p f o' →
    (∀ k, ∃ y ∈ GG p ι 1 0 0 ∩ RadiusValuationAtLeast p ι 0 (-(C : ℚ)), ∀ N, CongruentModFrobeniusCoboundary p 1 N (o k * β₀) y) →
    (∃ k N, ¬ CongrModFrobeniusSubOneRegular p ι N (o k * β₀) 0) →
    (∀ γ, a' γ ∈ LaurentFieldOfLevel p ι 0 ∧ IsTranslationAction p ι f z (a' γ) β₀ (β γ) ∧ β' γ ∈ WittDigitsVanishBelow p 1) →
    (∀ b ≥ e₀, WordFamilyCondition p ι ι' b c (C' * 8 ^ b) o o' z t β₀ β β') →
    ∃ c₂ : ℕ, ∀ γ, ∃ y ∈ GG p ι' 10 0 c₂ ∩ RadiusValuationAtLeast p ι' 0 (-1 / 2) ∩ WittDigitsVanishBelow p 1, Ce p f (β' γ) y)

def ConductorOfNormalForm : Prop := DD → DeepIsCoboundary → ReducedNormalFormExists → CartierIterateIdentity → CyclotomicSubfieldSpan → ReducedFormConductorStatement

section
variable (f : ℕ) [NeZero f]

def DifferentialPowerRatio (A N : ZMod f → M2 p P) (b : CyclicWittTuple p f P) (i : ZMod f) : P :=
  dg p (N i 0 1) 0 ^ (p ^ f - 1) * dg p (b2 p f fun k => b (i + k) ^ 2 / (A (i + k)).det) 0

end

end Loc
end G
end PadicSections
