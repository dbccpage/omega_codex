import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
namespace ConstantExtensionPoints
section P
variable {K L : Type} [Field K] [Field L]

theorem point_image_zero {a : K} (a' : L) (s : K → L → Prop) : im a' s (0 : Pt a) = 0 := by
  unfold im; rw [dif_neg]
  rintro ⟨P', x0, y0, x1, y1, ⟨h0, e0⟩, -⟩
  cases e0

theorem point_image_point_zero {a : K} (a' : L) (s : K → L → Prop) : im a' s (Point.zero : Pt a) = 0 :=
  point_image_zero a' s

theorem coords_unique₄ {a x y x' y' : K} {P : Pt a} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P x' y') : x = x' ∧ y = y' := by
  obtain ⟨h1, rfl⟩ := h; obtain ⟨h2, e⟩ := h'
  simp only [Point.some.injEq] at e; exact e

theorem ne_zero_of_coords₃ {a x y : K} {P : Pt a} (h : HasAffineCoordinates₂ P x y) : P ≠ 0 := by
  obtain ⟨h1, rfl⟩ := h; exact Point.some_ne_zero h1

theorem legendre_map (f : K →+* L) (a : K) : (LegendreAffineCurve a).map f = LegendreAffineCurve (f a) := by
  simp [LegendreAffineCurve, WeierstrassCurve.map]

theorem legendre_nonsingular_map_iff₂ (f : K →+* L) (a : K) (x y : K) : (LegendreAffineCurve (f a)).Nonsingular (f x) (f y) ↔ (LegendreAffineCurve a).Nonsingular x y := by
  rw [← legendre_map]; exact (LegendreAffineCurve a).map_nonsingular f.injective x y

theorem exists_eq_image_of_hasCoordsIn_range (f : K →+* L) {a : K} {a' : L} (ha : f a = a') (v : Pt a')
    (hv : HasCoordsIn₂ (Set.range f) v) : ∃ v0 : Pt a, v = im a' (fun x x' => f x = x') v0 := by
  rcases v with _ | ⟨x, y, h⟩
  · exact ⟨0, (point_image_point_zero _ _).symm⟩
  · obtain ⟨⟨x0, rfl⟩, ⟨y0, rfl⟩⟩ := hv _ _ ⟨h, rfl⟩
    subst ha
    have h0 := (legendre_nonsingular_map_iff₂ f a x0 y0).mp h
    obtain ⟨h', e⟩ := LtL_existsEquivariantCorrespondence_im_some f rfl h0
    exact ⟨.some x0 y0 h0, by rw [e]⟩

theorem hasCoordsIn_range_image (f : K →+* L) {a : K} {a' : L} (ha : f a = a') (v0 : Pt a) :
    HasCoordsIn₂ (Set.range f) (im a' (fun x x' => f x = x') v0) := by
  rcases v0 with _ | ⟨x, y, h⟩
  · rw [point_image_point_zero]; intro x y hc; exact absurd rfl (ne_zero_of_coords₃ hc)
  · obtain ⟨h', e⟩ := LtL_existsEquivariantCorrespondence_im_some f ha h
    rw [e]; intro x1 y1 hc
    obtain ⟨rfl, rfl⟩ := coords_unique₄ ⟨h', rfl⟩ hc
    exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩

theorem point_image_injective (f : K →+* L) {a : K} {a' : L} (ha : f a = a') :
    Function.Injective (im a' (fun x x' => f x = x') : Pt a → Pt a') := by
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) e
  · rfl
  · rw [point_image_point_zero] at e; obtain ⟨k, e2⟩ := LtL_existsEquivariantCorrespondence_im_some f ha h'; rw [e2] at e; cases e
  · rw [point_image_point_zero] at e; obtain ⟨k, e2⟩ := LtL_existsEquivariantCorrespondence_im_some f ha h; rw [e2] at e; cases e
  · obtain ⟨k, e1⟩ := LtL_existsEquivariantCorrespondence_im_some f ha h; obtain ⟨k', e2⟩ := LtL_existsEquivariantCorrespondence_im_some f ha h'
    rw [e1, e2] at e; simp only [Point.some.injEq] at e
    obtain ⟨e3, e4⟩ := e
    obtain rfl := f.injective e3; obtain rfl := f.injective e4; rfl

end P
end ConstantExtensionPoints
end PadicSections.G.LocalCurveModels
