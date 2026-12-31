import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section PXRM1
variable {K L : Type} [Field K] [Field L]
theorem coordinates_unique {a : K} {P : Pt a} {x y x' y' : K} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P x' y') : x = x' ∧ y = y' := by
  obtain ⟨hn, rfl⟩ := h
  obtain ⟨hn', e⟩ := h'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at e
  exact e
theorem point_eq_of_coordinates_eq {a : K} {P P' : Pt a} {x y : K} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P' x y) : P = P' := by
  obtain ⟨hn, rfl⟩ := h
  obtain ⟨hn', rfl⟩ := h'
  rfl
theorem not_coordinates_zero_point {a : K} {x y : K} : ¬ HasAffineCoordinates₂ (0 : Pt a) x y := by
  rintro ⟨hn, e⟩
  change WeierstrassCurve.Affine.Point.zero = _ at e
  cases e
theorem legendre_map_ringHom (f : K →+* L) (a : K) : (LegendreAffineCurve a).map f = LegendreAffineCurve (f a) := by
  ext <;> simp [LegendreAffineCurve]
theorem rt_range_im (f : K →+* L) {a : K} (a' : L) (u : Pt a) : HasCoordsIn₂ (Set.range f) (im a' (fun x x' => f x = x') u) := by
  unfold im
  split_ifs with h
  · intro x y hxy
    obtain ⟨x₀, y₀, x₁, y₁, -, hx, hy, hco⟩ := h.choose_spec
    obtain ⟨e1, e2⟩ := coordinates_unique hco hxy
    exact ⟨⟨x₀, hx.trans e1⟩, ⟨y₀, hy.trans e2⟩⟩
  · intro x y hxy
    exact (not_coordinates_zero_point hxy).elim
theorem image_zero_point_eq_zero (f : K →+* L) {a : K} (a' : L) : im a' (fun x x' => f x = x') (0 : Pt a) = 0 := by
  unfold im
  rw [dif_neg]
  rintro ⟨P', x, y, x', y', h0, -⟩
  exact not_coordinates_zero_point h0
theorem exists_im_eq_of_rt_range (f : K →+* L) (hf : Function.Injective f) {a : K} {a' : L} (ha : f a = a') (v : Pt a')
    (hv : HasCoordsIn₂ (Set.range f) v) : ∃ w : Pt a, im a' (fun x x' => f x = x') w = v := by
  subst ha
  cases v with
  | zero => exact ⟨0, image_zero_point_eq_zero f _⟩
  | some x' y' hn =>
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hv _ _ ⟨hn, rfl⟩
    have hn' : (LegendreAffineCurve a).Nonsingular x y := by
      rw [← WeierstrassCurve.Affine.map_nonsingular (W := LegendreAffineCurve a) hf, legendre_map_ringHom]
      exact hn
    refine ⟨WeierstrassCurve.Affine.Point.some x y hn', ?_⟩
    have hex : ∃ P' : Pt (f a), ∃ x₀ y₀ x₁ y₁, HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y hn') x₀ y₀ ∧ f x₀ = x₁ ∧ f y₀ = y₁ ∧ HasAffineCoordinates₂ P' x₁ y₁ :=
      ⟨_, x, y, f x, f y, ⟨hn', rfl⟩, rfl, rfl, ⟨hn, rfl⟩⟩
    unfold im
    rw [dif_pos hex]
    obtain ⟨x₀, y₀, x₁, y₁, h0, hx, hy, hco⟩ := hex.choose_spec
    obtain ⟨e1, e2⟩ := coordinates_unique h0 ⟨hn', rfl⟩
    subst e1 e2 hx hy
    exact point_eq_of_coordinates_eq hco ⟨hn, rfl⟩
end PXRM1
end PadicSections.G.LocalCurveModels
