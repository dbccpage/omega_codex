import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltLegendreCurve.PointActionStatement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory WeierstrassCurve.Affine

section P
variable {B : Type} [Field B] {t : B} (T : B →+* B) (ht : T t = t) (h2 : (2 : B) ≠ 0) (h0 : t ≠ 0) (h1 : t ≠ 1)
include ht

omit h2 h0 h1 in
theorem legendre_map_eq_self : (LegendreAffineCurve t).map T = LegendreAffineCurve t := by
  simp only [LegendreAffineCurve]; ext <;> simp [ht]

theorem legendrePointMap_some {x y : B} (h : (LegendreAffineCurve t).Nonsingular x y) :
    ∃ h', LegendrePointMap₂ T ht h2 h0 h1 (Point.some x y h) = Point.some (T x) (T y) h' := ⟨_, rfl⟩

theorem legendrePointMap_coordinates {p : Pt t} {x y : B} (h : HasAffineCoordinates₂ p x y) : HasAffineCoordinates₂ (LegendrePointMap₂ T ht h2 h0 h1 p) (T x) (T y) := by
  obtain ⟨h', rfl⟩ := h
  exact ⟨_, rfl⟩

theorem legendrePointMap_add (p q : Pt t) :
    LegendrePointMap₂ T ht h2 h0 h1 (p + q) = LegendrePointMap₂ T ht h2 h0 h1 p + LegendrePointMap₂ T ht h2 h0 h1 q := by
  have hW := legendre_map_eq_self T ht
  have hneg : ∀ x y : B, (LegendreAffineCurve t).negY (T x) (T y) = T ((LegendreAffineCurve t).negY x y) := fun x y => by
    have := map_negY (W' := LegendreAffineCurve t) T x y; rwa [hW] at this
  have hslope : ∀ x₁ x₂ y₁ y₂ : B, (LegendreAffineCurve t).slope (T x₁) (T x₂) (T y₁) (T y₂) = T ((LegendreAffineCurve t).slope x₁ x₂ y₁ y₂) :=
    fun x₁ x₂ y₁ y₂ => by have := map_slope (W := LegendreAffineCurve t) T x₁ x₂ y₁ y₂; rwa [hW] at this
  have haddX : ∀ x₁ x₂ ℓ : B, (LegendreAffineCurve t).addX (T x₁) (T x₂) (T ℓ) = T ((LegendreAffineCurve t).addX x₁ x₂ ℓ) := fun x₁ x₂ ℓ => by
    have := map_addX (W' := LegendreAffineCurve t) T x₁ x₂ ℓ; rwa [hW] at this
  have haddY : ∀ x₁ x₂ y₁ ℓ : B, (LegendreAffineCurve t).addY (T x₁) (T x₂) (T y₁) (T ℓ) = T ((LegendreAffineCurve t).addY x₁ x₂ y₁ ℓ) :=
    fun x₁ x₂ y₁ ℓ => by have := map_addY (W' := LegendreAffineCurve t) T x₁ y₁ x₂ ℓ; rwa [hW] at this
  rcases p with _ | ⟨x₁, y₁, hp⟩ <;> rcases q with _ | ⟨x₂, y₂, hq⟩
  · rfl
  · show LegendrePointMap₂ T ht h2 h0 h1 (0 + _) = 0 + _; rw [zero_add, zero_add]
  · show LegendrePointMap₂ T ht h2 h0 h1 (_ + 0) = _ + 0; rw [add_zero, add_zero]
  · by_cases hxy : x₁ = x₂ ∧ y₁ = (LegendreAffineCurve t).negY x₂ y₂
    · rw [Point.add_of_Y_eq hxy.1 hxy.2]
      show 0 = Point.some (T x₁) (T y₁) _ + Point.some (T x₂) (T y₂) _
      rw [Point.add_of_Y_eq (congrArg T hxy.1) (by rw [hneg, hxy.2])]
    · rw [Point.add_some hxy]
      have hxy' : ¬(T x₁ = T x₂ ∧ T y₁ = (LegendreAffineCurve t).negY (T x₂) (T y₂)) := fun h =>
        hxy ⟨T.injective h.1, T.injective (by rw [h.2, hneg])⟩
      show Point.some _ _ _ = Point.some (T x₁) (T y₁) _ + Point.some (T x₂) (T y₂) _
      rw [Point.add_some hxy', Point.some.injEq, hslope, haddX, haddY]
      exact ⟨rfl, rfl⟩

def LegendrePointAddHom : Pt t →+ Pt t where
  toFun := LegendrePointMap₂ T ht h2 h0 h1
  map_zero' := rfl
  map_add' := legendrePointMap_add T ht h2 h0 h1

end P
end PadicSections.G.LocalCurveModels
