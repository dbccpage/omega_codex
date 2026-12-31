import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.FunctionUnitDecomposition
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.PlaceValuations

noncomputable section

open Polynomial IntermediateField

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem valuation_affineLocalParameter_zpow_mul (C : KCurve K F f) {a b : K} {V : B.HPlace K F} (hV : C.IsFirstChartPoint V a b) {n : ℤ}
    {u : F} (hu : isUnitAtAffinePoint C a b u) :
    V.1.valuation (affineLocalParameter C a b ^ n * u) = V.1.valuation (affineLocalParameter C a b) ^ n := by
  rw [map_mul, map_zpow₀, hu.2 V hV, mul_one]

theorem valuation_affineLocalParameter_pos (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) (a b : K) (V : B.HPlace K F) :
    0 < V.1.valuation (affineLocalParameter C a b) :=
  zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (affineLocalParameter_ne C hy a b))

theorem affineLocalParameter_zpow_mul_mem_iff (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} {V : B.HPlace K F}
    (hV : C.IsFirstChartPoint V a b) {n : ℤ} {u : F} (hu : isUnitAtAffinePoint C a b u) :
    affineLocalParameter C a b ^ n * u ∈ V.1 ↔ 0 ≤ n := by
  rw [← V.1.valuation_le_one_iff, valuation_affineLocalParameter_zpow_mul C hV hu,
    zpow_le_one_iff_right_of_lt_one₀ (valuation_affineLocalParameter_pos C hy a b V) (affineLocalParameter_lt C hV)]

theorem place_at_affine_point_unique (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} (hab : b ^ 2 = f.eval a)
    (hsq : b = 0 → Squarefree f) (h2 : (2 : K) ≠ 0) {V W : B.HPlace K F} (hV : C.IsFirstChartPoint V a b)
    (hW : C.IsFirstChartPoint W a b) : V = W := by
  apply Subtype.ext
  ext h
  by_cases hh : h = 0
  · subst hh
    exact ⟨fun _ => W.1.zero_mem, fun _ => V.1.zero_mem⟩
  obtain ⟨n, u, hu, rfl⟩ := isParameterPowMulUnit_of_ne_zero C hy hab hsq h2 hh
  rw [affineLocalParameter_zpow_mul_mem_iff C hy hV hu, affineLocalParameter_zpow_mul_mem_iff C hy hW hu]

theorem isUnif_affineLocalParameter (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} (hab : b ^ 2 = f.eval a)
    (hsq : b = 0 → Squarefree f) (h2 : (2 : K) ≠ 0) {V : B.HPlace K F} (hV : C.IsFirstChartPoint V a b) :
    B.IsUnif V (affineLocalParameter C a b) := by
  refine ⟨affineLocalParameter_lt C hV, fun h hh => ?_⟩
  by_cases h0 : h = 0
  · subst h0
    rw [map_zero]
    exact zero_le
  obtain ⟨n, u, hu, rfl⟩ := isParameterPowMulUnit_of_ne_zero C hy hab hsq h2 h0
  rw [valuation_affineLocalParameter_zpow_mul C hV hu] at hh ⊢
  have hp := valuation_affineLocalParameter_pos C hy a b V
  have hl := affineLocalParameter_lt C hV
  have hn : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ hp hl).1 hh
  have := zpow_le_zpow_right_of_le_one₀ hp hl.le (show (1 : ℤ) ≤ n by omega)
  simpa using this

theorem isUnif_x_sub_of_ne_zero (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} (hab : b ^ 2 = f.eval a)
    (h2 : (2 : K) ≠ 0) {V : B.HPlace K F} (hV : C.IsFirstChartPoint V a b) (hb : b ≠ 0) :
    B.IsUnif V (C.x - algebraMap K F a) := by
  have := isUnif_affineLocalParameter C hy hab (fun e => absurd e hb) h2 hV
  simpa [affineLocalParameter, hb] using this

theorem unif_y (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} (hab : b ^ 2 = f.eval a)
    (hsq : Squarefree f) (h2 : (2 : K) ≠ 0) {V : B.HPlace K F} (hV : C.IsFirstChartPoint V a b) (hb : b = 0) :
    B.IsUnif V C.y := by
  have := isUnif_affineLocalParameter C hy hab (fun _ => hsq) h2 hV
  simpa [affineLocalParameter, hb] using this

end K
end PadicSections

end
