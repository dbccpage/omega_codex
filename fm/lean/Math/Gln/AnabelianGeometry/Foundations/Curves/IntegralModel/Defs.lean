import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PowMulMemAdjoinGenerator

open Polynomial

theorem pow_mul_mem {R Kf L : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field Kf] [Field L] [Algebra R Kf] [IsFractionRing R Kf] [Algebra Kf L] [Algebra R L]
    [IsScalarTower R Kf L] [Algebra.IsSeparable Kf L]
    (B : PowerBasis Kf L) (hint : IsIntegral R B.gen) (e : R) (u : L) (m : ℕ)
    (hu : u * aeval B.gen (minpoly Kf B.gen).derivative = 1)
    (hum : algebraMap R L e ^ m * u ∈ Algebra.adjoin R ({B.gen} : Set L))
    {w : L} (hw : IsIntegral R w) :
    ∃ M : ℕ, algebraMap R L e ^ M * w ∈ Algebra.adjoin R ({B.gen} : Set L) := by
  have := B.finite
  have hd := Algebra.discr_mul_isIntegral_mem_adjoin Kf hint hw
  rw [Algebra.discr_powerBasis_eq_norm] at hd
  have hi : IsIntegral R (algebraMap R L e ^ m * u) :=
    (mem_integralClosure_iff R L).mp (adjoin_le_integralClosure hint hum)
  have hn : IsIntegral R (Algebra.norm Kf (algebraMap R L e ^ m * u)) := Algebra.isIntegral_norm Kf hi
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn
  set N' := Algebra.norm Kf (aeval B.gen (minpoly Kf B.gen).derivative)
  set n := Module.finrank Kf L
  have key : Algebra.norm Kf (algebraMap R L e ^ m * u) * N' = (algebraMap R Kf e) ^ (m * n) := by
    rw [← map_mul, mul_assoc, hu, mul_one, IsScalarTower.algebraMap_apply R Kf L, ← map_pow,
      Algebra.norm_algebraMap, ← pow_mul]
  set t := n * (n - 1) / 2
  have hK : algebraMap R Kf ((-1) ^ t * r) * ((-1) ^ t * N') = algebraMap R Kf e ^ (m * n) := by
    rw [map_mul, map_pow, map_neg, map_one, hr]
    calc (-1 : Kf) ^ t * Algebra.norm Kf (algebraMap R L e ^ m * u) * ((-1) ^ t * N')
        = ((-1) ^ t * (-1) ^ t) * (Algebra.norm Kf (algebraMap R L e ^ m * u) * N') := by ring
      _ = _ := by rw [← mul_pow, key, neg_one_mul, neg_neg, one_pow, one_mul]
  refine ⟨m * n, ?_⟩
  have heq : algebraMap R L e ^ (m * n) * w =
      algebraMap R L ((-1) ^ t * r) * (((-1) ^ t * N') • w) := by
    rw [Algebra.smul_def, ← mul_assoc, IsScalarTower.algebraMap_apply R Kf L ((-1) ^ t * r),
      ← map_mul, hK, map_pow, ← IsScalarTower.algebraMap_apply]
  rw [heq]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hd

end PowMulMemAdjoinGenerator
end G
end PadicSections
