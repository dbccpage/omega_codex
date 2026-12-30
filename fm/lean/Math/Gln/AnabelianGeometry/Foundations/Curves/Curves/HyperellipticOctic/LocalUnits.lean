import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.AffineValues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticOctic.CoordinateIndependence

noncomputable section

open Polynomial IntermediateField

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

open Classical in
def affineLocalParameter (C : KCurve K F f) (a b : K) : F := if b = 0 then C.y else C.x - algebraMap K F a

def isUnitAtAffinePoint (C : KCurve K F f) (a b : K) (u : F) : Prop :=
  u ≠ 0 ∧ ∀ V, C.IsFirstChartPoint V a b → V.1.valuation u = 1

def isParameterPowMulUnit (C : KCurve K F f) (a b : K) (h : F) : Prop :=
  ∃ n : ℤ, ∃ u, isUnitAtAffinePoint C a b u ∧ h = affineLocalParameter C a b ^ n * u

theorem x_sub_algebraMap_ne_zero (C : KCurve K F f) (a : K) : C.x - algebraMap K F a ≠ 0 := by
  intro e
  have : aeval C.x (X - Polynomial.C a) = aeval C.x (0 : K[X]) := by simp [e]
  exact X_sub_C_ne_zero a (transcendental_iff_injective.1 C.tr this)

theorem y_ne_zero_of_notMem_adjoin (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) : C.y ≠ 0 := by
  intro e; exact hy (e ▸ zero_mem _)

theorem affineLocalParameter_ne (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) (a b : K) : affineLocalParameter C a b ≠ 0 := by
  unfold affineLocalParameter
  split_ifs
  · exact y_ne_zero_of_notMem_adjoin C hy
  · exact x_sub_algebraMap_ne_zero C a

theorem affineLocalParameter_lt (C : KCurve K F f) {a b : K} {V : B.HPlace K F} (hV : C.IsFirstChartPoint V a b) :
    V.1.valuation (affineLocalParameter C a b) < 1 := by
  unfold affineLocalParameter
  split_ifs with hb
  · have := hV.2; rwa [hb, map_zero, sub_zero] at this
  · exact hV.1

theorem isUnitAtAffinePoint_mul (C : KCurve K F f) {a b : K} {u w : F} (hu : isUnitAtAffinePoint C a b u)
    (hw : isUnitAtAffinePoint C a b w) : isUnitAtAffinePoint C a b (u * w) :=
  ⟨mul_ne_zero hu.1 hw.1, fun V hV => by rw [map_mul, hu.2 V hV, hw.2 V hV, one_mul]⟩

theorem isUnitAtAffinePoint_inv (C : KCurve K F f) {a b : K} {u : F} (hu : isUnitAtAffinePoint C a b u) :
    isUnitAtAffinePoint C a b u⁻¹ :=
  ⟨inv_ne_zero hu.1, fun V hV => by rw [map_inv₀, hu.2 V hV, inv_one]⟩

theorem isUnitAtAffinePoint_good (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} {P Q : K[X]}
    (h : P.eval a + Q.eval a * b ≠ 0) : isUnitAtAffinePoint C a b (aeval C.x P + aeval C.x Q * C.y) := by
  refine ⟨fun e => ?_, fun V hV => valuation_eq_one_of_value_ne_zero₅ C hV h⟩
  obtain ⟨rfl, rfl⟩ := eq_zero_of_aeval_add_aeval_mul_y C hy e
  simp at h

theorem isUnitAtAffinePoint_dec (C : KCurve K F f) {a b : K} {u : F} (hu : isUnitAtAffinePoint C a b u) :
    isParameterPowMulUnit C a b u := ⟨0, u, hu, by simp⟩

theorem isParameterPowMulUnit_mul (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} {g h : F}
    (hg : isParameterPowMulUnit C a b g) (hh : isParameterPowMulUnit C a b h) : isParameterPowMulUnit C a b (g * h) := by
  obtain ⟨m, u, hu, rfl⟩ := hg
  obtain ⟨n, w, hw, rfl⟩ := hh
  refine ⟨m + n, u * w, isUnitAtAffinePoint_mul C hu hw, ?_⟩
  rw [zpow_add₀ (affineLocalParameter_ne C hy a b)]; ring

theorem isParameterPowMulUnit_inv (C : KCurve K F f) {a b : K} {h : F}
    (hh : isParameterPowMulUnit C a b h) : isParameterPowMulUnit C a b h⁻¹ := by
  obtain ⟨n, u, hu, rfl⟩ := hh
  refine ⟨-n, u⁻¹, isUnitAtAffinePoint_inv C hu, ?_⟩
  rw [mul_inv, zpow_neg]

theorem isParameterPowMulUnit_pow (C : KCurve K F f) (hy : C.y ∉ K⟮C.x⟯) {a b : K} {h : F}
    (hh : isParameterPowMulUnit C a b h) (m : ℕ) : isParameterPowMulUnit C a b (h ^ m) := by
  induction m with
  | zero => exact ⟨0, 1, ⟨one_ne_zero, fun V _ => by simp⟩, by simp⟩
  | succ m ih => rw [pow_succ]; exact isParameterPowMulUnit_mul C hy ih hh

theorem isParameterPowMulUnit_par (C : KCurve K F f) {a b : K} : isParameterPowMulUnit C a b (affineLocalParameter C a b) :=
  ⟨1, 1, ⟨one_ne_zero, fun V _ => by simp⟩, by simp⟩

end K
end PadicSections

end
