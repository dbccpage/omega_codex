import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.CoordinateRing

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

def FactorsAsPowMulUnitAtPoint (X0 Y0 : F) (a b : K) (t h : F) : Prop :=
  ∃ n : ℤ, ∃ u : F, IsUnitAtPoint X0 Y0 a b u ∧ h = t ^ n * u

theorem factorsAsPowMulUnitAtPoint_good {X0 Y0 : F} {a b : K} {t u : F} (hu : IsUnitAtPoint X0 Y0 a b u) :
    FactorsAsPowMulUnitAtPoint X0 Y0 a b t u := ⟨0, u, hu, by simp⟩

theorem factorsAsPowMulUnitAtPoint_t {X0 Y0 : F} {a b : K} (t : F) : FactorsAsPowMulUnitAtPoint X0 Y0 a b t t :=
  ⟨1, 1, isUnitAtPoint_one, by simp⟩

theorem factorsAsPowMulUnitAtPoint_mul {X0 Y0 : F} {a b : K} {t h h' : F} (ht : t ≠ 0)
    (hh : FactorsAsPowMulUnitAtPoint X0 Y0 a b t h) (hh' : FactorsAsPowMulUnitAtPoint X0 Y0 a b t h') :
    FactorsAsPowMulUnitAtPoint X0 Y0 a b t (h * h') := by
  obtain ⟨n, u, hu, rfl⟩ := hh
  obtain ⟨m, w, hw, rfl⟩ := hh'
  refine ⟨n + m, u * w, isUnitAtPoint_mul hu hw, ?_⟩
  rw [zpow_add₀ ht]; ring

theorem factorsAsPowMulUnitAtPoint_inv {X0 Y0 : F} {a b : K} {t h : F} (hh : FactorsAsPowMulUnitAtPoint X0 Y0 a b t h) :
    FactorsAsPowMulUnitAtPoint X0 Y0 a b t h⁻¹ := by
  obtain ⟨n, u, hu, rfl⟩ := hh
  exact ⟨-n, u⁻¹, isUnitAtPoint_inv hu, by rw [mul_inv, zpow_neg]⟩

theorem factorsAsPowMulUnitAtPoint_pow {X0 Y0 : F} {a b : K} {t h : F} (ht : t ≠ 0)
    (hh : FactorsAsPowMulUnitAtPoint X0 Y0 a b t h) (k : ℕ) : FactorsAsPowMulUnitAtPoint X0 Y0 a b t (h ^ k) := by
  induction k with
  | zero => simpa using factorsAsPowMulUnitAtPoint_good (t := t) (isUnitAtPoint_one (X0 := X0) (Y0 := Y0) (a := a) (b := b))
  | succ k ih => rw [pow_succ]; exact factorsAsPowMulUnitAtPoint_mul ht ih hh

theorem factorsAsPowMulUnitAtPoint_poly {X0 Y0 : F} {a b : K} {t : F} (ht : t ≠ 0)
    (hx : FactorsAsPowMulUnitAtPoint X0 Y0 a b t (X0 - algebraMap K F a)) (D : K[X]) (hD : aeval X0 D ≠ 0) :
    FactorsAsPowMulUnitAtPoint X0 Y0 a b t (aeval X0 D) := by
  have hD0 : D ≠ 0 := by rintro rfl; exact hD (by simp)
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd D hD0 a
  have hqa : q.eval a ≠ 0 := fun h => hnd (dvd_iff_isRoot.2 h)
  have e : aeval X0 D = (X0 - algebraMap K F a) ^ (D.rootMultiplicity a) * aeval X0 q := by
    conv_lhs => rw [hq]
    simp [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  rw [e]
  exact factorsAsPowMulUnitAtPoint_mul ht (factorsAsPowMulUnitAtPoint_pow ht hx _) (factorsAsPowMulUnitAtPoint_good (isUnitAtPoint_poly q hqa))
