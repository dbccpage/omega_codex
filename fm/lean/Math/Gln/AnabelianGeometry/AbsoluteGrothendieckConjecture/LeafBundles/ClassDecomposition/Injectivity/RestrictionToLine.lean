import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open Finsupp

noncomputable section

variable {σ : Type*} [DecidableEq σ] {R : Type*} [CommRing R]

def coordLineRestrictionFun (i : σ) (f : MvPowerSeries σ R) : PowerSeries R :=
  PowerSeries.mk fun k => MvPowerSeries.coeff (single i k) f

theorem coordLineRestrictionFun_coeff (i : σ) (f : MvPowerSeries σ R) (k : ℕ) :
    PowerSeries.coeff k (coordLineRestrictionFun i f) = MvPowerSeries.coeff (single i k) f := by
  simp [coordLineRestrictionFun, PowerSeries.coeff_mk]

theorem coordLineRestrictionFun_mul (i : σ) (f g : MvPowerSeries σ R) :
    coordLineRestrictionFun i (f * g) = coordLineRestrictionFun i f * coordLineRestrictionFun i g := by
  ext k
  rw [coordLineRestrictionFun_coeff, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul, antidiagonal_single,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [coordLineRestrictionFun_coeff]

def coordLineRestriction (i : σ) : MvPowerSeries σ R →+* PowerSeries R where
  toFun := coordLineRestrictionFun i
  map_one' := by
    ext k
    rw [coordLineRestrictionFun_coeff, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg, if_neg hk]
      intro h
      exact hk (by simpa using DFunLike.congr_fun h i)
  map_mul' := coordLineRestrictionFun_mul i
  map_zero' := by ext k; simp [coordLineRestrictionFun_coeff]
  map_add' f g := by ext k; simp [coordLineRestrictionFun_coeff]

theorem coordLineRestriction_coeff (i : σ) (f : MvPowerSeries σ R) (k : ℕ) :
    PowerSeries.coeff k (coordLineRestriction i f) = MvPowerSeries.coeff (single i k) f :=
  coordLineRestrictionFun_coeff i f k

theorem coordLineRestriction_C (i : σ) (c : R) : coordLineRestriction i (MvPowerSeries.C c) = PowerSeries.C c := by
  ext k
  rw [coordLineRestriction_coeff, MvPowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg, if_neg hk]
    intro h
    exact hk (by simpa using DFunLike.congr_fun h i)

theorem coordLineRestriction_X_ne (i : σ) {j : σ} (hj : j ≠ i) :
    coordLineRestriction i (MvPowerSeries.X j : MvPowerSeries σ R) = 0 := by
  ext k
  rw [coordLineRestriction_coeff, MvPowerSeries.coeff_X, map_zero, if_neg]
  intro h
  have h1 := DFunLike.congr_fun h j
  simp [single_apply, hj.symm, hj] at h1

theorem coordLineRestriction_constantCoeff (i : σ) (f : MvPowerSeries σ R) :
    PowerSeries.constantCoeff (coordLineRestriction i f) = MvPowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coordLineRestriction_coeff, single_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem coordLineRestriction_pderiv (i : σ) (f : MvPowerSeries σ R) :
    coordLineRestriction i (CompatibilityTheory.MvPowerSeries.pderiv (R := R) i f) = CompatibilityTheory.PowerSeries.derivative R (coordLineRestriction i f) := by
  ext k
  rw [coordLineRestriction_coeff, MvPowerSeries.coeff_pderiv, PowerSeries.coeff_derivative, coordLineRestriction_coeff,
    ← single_add]
  simp

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
