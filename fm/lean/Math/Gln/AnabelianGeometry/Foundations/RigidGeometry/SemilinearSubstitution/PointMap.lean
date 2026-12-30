import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.LegendreCurvePoints
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
section U5Ua
variable {K L : Type} [Field K] [Field L]

theorem legendre_map_eq (φ : K →+* L) {a : K} {a' : L} (h : φ a = a') : (LegendreAffineCurve a).map φ = LegendreAffineCurve a' := by
  subst h
  simp only [LegendreAffineCurve, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem legendre_nonsingular_ringHom_iff (φ : K →+* L) {a : K} {a' : L} (h : φ a = a') (x y : K) :
    (LegendreAffineCurve a').Nonsingular (φ x) (φ y) ↔ (LegendreAffineCurve a).Nonsingular x y := by
  rw [← legendre_map_eq φ h]
  exact (LegendreAffineCurve a).map_nonsingular φ.injective x y

def LegendrePointMap (φ : K →+* L) {a : K} {a' : L} (h : φ a = a') : Pt a → Pt a'
  | 0 => 0
  | .some x y hxy => .some (φ x) (φ y) ((legendre_nonsingular_ringHom_iff φ h x y).2 hxy)

theorem coords_legendrePointMap (φ : K →+* L) {a : K} {a' : L} (h : φ a = a') {P : Pt a} {x y : K} (hP : HasAffineCoordinates₂ P x y) :
    HasAffineCoordinates₂ (LegendrePointMap φ h P) (φ x) (φ y) := by
  obtain ⟨hxy, rfl⟩ := hP
  exact ⟨(legendre_nonsingular_ringHom_iff φ h x y).2 hxy, rfl⟩

theorem legendre_coords_unique {a : K} {P : Pt a} {x y x' y' : K} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P x' y') : x = x' ∧ y = y' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, h2⟩ := h'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at h2
  exact h2

theorem im_eq_legendrePointMap (φ : K →+* L) {a : K} {a' : L} (h : φ a = a') (P : Pt a) :
    im a' (fun x x' => φ x = x') P = LegendrePointMap φ h P := by
  unfold im
  cases P with
  | zero =>
    rw [dif_neg]
    · rfl
    · rintro ⟨P', x, y, x', y', ⟨_, hc⟩, -⟩
      cases hc
  | some x y hxy =>
    have hex : ∃ P' : Pt a', ∃ x₀ y₀ x' y', HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y hxy) x₀ y₀ ∧
        φ x₀ = x' ∧ φ y₀ = y' ∧ HasAffineCoordinates₂ P' x' y' :=
      ⟨_, x, y, φ x, φ y, ⟨hxy, rfl⟩, rfl, rfl, coords_legendrePointMap φ h ⟨hxy, rfl⟩⟩
    rw [dif_pos hex]
    obtain ⟨x₀, y₀, x', y', h1, h2, h3, h4⟩ := hex.choose_spec
    obtain ⟨rfl, rfl⟩ := legendre_coords_unique ⟨hxy, rfl⟩ h1
    subst h2 h3
    obtain ⟨_, h5⟩ := h4
    rw [h5]; rfl

end U5Ua

section U5Ua2
variable {K L : Type} [Field K] [Field L]
open WeierstrassCurve.Affine in
theorem legendre_negY_map (φ : K →+* L) {a : K} {a' : L} (h : φ a = a') (x y : K) :
    (LegendreAffineCurve a').negY (φ x) (φ y) = φ ((LegendreAffineCurve a).negY x y) := by
  rw [← legendre_map_eq φ h]; exact (LegendreAffineCurve a).map_negY φ x y

open WeierstrassCurve.Affine in
theorem legendrePointMap_add₂ (φ : K →+* L) {a : K} {a' : L} (h : φ a = a') (P Q : Pt a) :
    LegendrePointMap φ h (P + Q) = LegendrePointMap φ h P + LegendrePointMap φ h Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = (LegendreAffineCurve a).negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    change (0 : Pt a') = Point.some _ _ _ + Point.some _ _ _
    rw [Point.add_of_Y_eq (congr_arg φ hxy.1) (by rw [hxy.2, legendre_negY_map φ h])]
  · have hxy' : ¬ (φ x₁ = φ x₂ ∧ φ y₁ = (LegendreAffineCurve a').negY (φ x₂) (φ y₂)) := fun h' =>
      hxy ⟨φ.injective h'.1, φ.injective (by rw [h'.2, legendre_negY_map φ h])⟩
    rw [Point.add_some hxy]
    change Point.some _ _ _ = Point.some _ _ _ + Point.some _ _ _
    rw [Point.add_some hxy']
    have hW := legendre_map_eq φ h
    subst h
    simp only [Point.some.injEq]
    rw [← hW, map_slope, map_addX, map_addY]
    exact ⟨rfl, rfl⟩

def LegendrePointHom (φ : K →+* L) {a : K} {a' : L} (h : φ a = a') : Pt a →+ Pt a' where
  toFun := LegendrePointMap φ h
  map_zero' := rfl
  map_add' := legendrePointMap_add₂ φ h

end U5Ua2
end PadicSections.G.LocalCurveModels
