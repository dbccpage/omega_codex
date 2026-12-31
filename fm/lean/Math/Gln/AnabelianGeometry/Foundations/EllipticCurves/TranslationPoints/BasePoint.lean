import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section D
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

def IsChordBasePoint (x : K) (e : Fin (r + 1) → ℕ) (x₀ y₀ : S) : Prop :=
  ‖x₀‖ ≤ 1 ∧ (∀ j, e j = 0 → ‖x₀ - C.co x j 0‖ = 1) ∧ ‖y₀‖ = 1

def ChordUnit (x y : K) (x₀ y₀ x₁ y₁ : S) : K :=
  1 - C.c ((x₁ - x₀) / (y₁ + y₀)) * (y + C.c y₀) * Ring.inverse (x - C.c x₀)

def ChordMapHypotheses (la : S) (x y : K) (e : Fin (r + 1) → ℕ) (ρ₀ : ℝ) : Prop :=
  IsAlgClosed S ∧ 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧ ‖(2 : S)‖ = 1 ∧ ‖la‖ = 1 ∧ ‖la - 1‖ = 1 ∧
    x ∈ C.A ∧ y ∈ C.A ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ y ^ 2 = x * (x - 1) * (x - C.c la) ∧
    (∀ j (n : ℤ), n < -(2 * e j : ℤ) → ‖C.co x j n‖ ≤ ρ₀) ∧ (∀ j (n : ℤ), n < -(3 * e j : ℤ) → ‖C.co y j n‖ ≤ ρ₀) ∧
    (∀ j, 0 < e j → ‖C.co x j (-(2 * e j : ℤ))‖ = 1)
end D

def SmallTranslationBound : Prop := ∀ (S : Type) [NormedField S] (la : S), IsUltrametricDist S → ‖(2 : S)‖ = 1 → ‖la‖ = 1 → ‖la - 1‖ = 1 →
  ∀ (p₀ : Pt la) (x₀ y₀ : S), HasAffineCoordinates₂ p₀ x₀ y₀ → ‖x₀‖ ≤ 1 → ‖y₀‖ = 1 → ∀ p ∈ NearOriginSubgroup la 1,
    ∃ x₁ y₁, HasAffineCoordinates₂ (p₀ + p) x₁ y₁ ∧ ‖x₁ - x₀‖ < 1 ∧ ‖y₁ - y₀‖ < 1

def NearPointDifferenceSize : Prop := ∀ (S : Type) [NormedField S] (la : S), IsUltrametricDist S → ‖(2 : S)‖ = 1 → ‖la‖ = 1 → ‖la - 1‖ = 1 →
  ∀ (p₀ p₁ : Pt la) (x₀ y₀ x₁ y₁ : S), HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → ‖x₀‖ ≤ 1 → ‖y₀‖ = 1 → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 →
    p₁ ≠ p₀ → ∃ xg yg, HasAffineCoordinates₂ (p₁ - p₀) xg yg ∧ 1 < ‖xg‖ ∧ ‖xg‖ ≤ ‖yg‖ ∧ ‖xg‖ = ‖(x₁ - x₀) / (y₁ + y₀)‖ * ‖yg‖

def ChordClassChainRule : Prop := ∀ (r : ℕ) (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K)
    (la : S) (x y : K) (e : Fin (r + 1) → ℕ) (ρ₀ : ℝ), ChordMapHypotheses C la x y e ρ₀ →
  ∀ (p₀ p₁ p₂ : Pt la) (x₀ y₀ x₁ y₁ x₂ y₂ : S), HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → HasAffineCoordinates₂ p₂ x₂ y₂ → IsChordBasePoint C x e x₀ y₀ →
    ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 → ‖x₂ - x₁‖ < 1 → ‖y₂ - y₁‖ < 1 →
    C.toCe.cl (ChordUnit C x y x₀ y₀ x₂ y₂) - C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) -
      C.toCe.cl (ChordUnit C x y x₁ y₁ x₂ y₂) ∈ C.toCe.G ρ₀

def ChordClassBasePointIndependence : Prop := ∀ (r : ℕ) (O S K : Type) [NormedCommRing O] [NormedField S] [NormedCommRing K] (D : PolarGapData r O) (C : PolarGapLaurentChart D S K)
    (la : S) (x y : K) (e : Fin (r + 1) → ℕ) (ρ₀ : ℝ), ChordMapHypotheses C la x y e ρ₀ →
  ∀ (p₀ p₁ q₀ q₁ : Pt la) (x₀ y₀ x₁ y₁ a₀ b₀ a₁ b₁ : S), HasAffineCoordinates₂ p₀ x₀ y₀ → HasAffineCoordinates₂ p₁ x₁ y₁ → HasAffineCoordinates₂ q₀ a₀ b₀ → HasAffineCoordinates₂ q₁ a₁ b₁ →
    IsChordBasePoint C x e x₀ y₀ → IsChordBasePoint C x e a₀ b₀ → ‖x₁ - x₀‖ < 1 → ‖y₁ - y₀‖ < 1 → ‖a₁ - a₀‖ < 1 → ‖b₁ - b₀‖ < 1 →
    p₁ - p₀ = q₁ - q₀ →
    C.toCe.cl (ChordUnit C x y x₀ y₀ x₁ y₁) - C.toCe.cl (ChordUnit C x y a₀ b₀ a₁ b₁) ∈ C.toCe.G ρ₀

end PadicSections.G.LocalCurveModels
