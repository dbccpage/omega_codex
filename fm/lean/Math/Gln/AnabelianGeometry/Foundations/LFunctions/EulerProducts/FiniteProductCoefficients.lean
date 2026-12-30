import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.GeometricSeries

noncomputable section

open PowerSeries

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {R : Type} [CommRing R] {I : Type}

theorem hC_zero (A : Multiset R) : hC A 0 = 1 := by
  simp [hC, coeff_zero_eq_constantCoeff, map_multiset_prod, Multiset.map_map, Function.comp_def]

def eulerFactorSeries (dg : I → ℕ) (hdg : ∀ x, 1 ≤ dg x) (A : I → Multiset R) (x : I) : PowerSeries R :=
  expand (dg x) (Nat.one_le_iff_ne_zero.mp (hdg x)) (geometricSeriesProd (A x))

def eulerFactorLogDeriv (dg : I → ℕ) (hdg : ∀ x, 1 ≤ dg x) (A : I → Multiset R) (x : I) : PowerSeries R :=
  (dg x : PowerSeries R) * expand (dg x) (Nat.one_le_iff_ne_zero.mp (hdg x)) (geometricLogDerivSum (A x))

theorem eulerFactorSeries_coeff (dg : I → ℕ) (hdg : ∀ x, 1 ≤ dg x) (A : I → Multiset R) (x : I) (k : ℕ) :
    coeff k (eulerFactorSeries dg hdg A x) = if dg x ∣ k then hC (A x) (k / dg x) else 0 := by
  rw [eulerFactorSeries, coeff_expand]; rfl

theorem eulerFactorLogDeriv_coeff (dg : I → ℕ) (hdg : ∀ x, 1 ≤ dg x) (A : I → Multiset R) (x : I) (m : ℕ) :
    coeff m (eulerFactorLogDeriv dg hdg A x) = if m = 0 then 0 else if dg x ∣ m then
      (dg x : R) * ((A x).map fun a => a ^ (m / dg x)).sum else 0 := by
  rw [eulerFactorLogDeriv, ← map_natCast (C (R := R)), coeff_C_mul, coeff_expand]
  by_cases hm : m = 0
  · subst hm; simp [geometricLogDerivSum_coeff]
  · rw [if_neg hm]
    split_ifs with h
    · rw [geometricLogDerivSum_coeff, if_neg (Nat.div_pos (Nat.le_of_dvd (by omega) h) (hdg x)).ne']
    · simp

theorem euler_logDeriv_expanded_local_factor (dg : I → ℕ) (hdg : ∀ x, 1 ≤ dg x) (A : I → Multiset R) (x : I) :
    X * derivative (R := R) (eulerFactorSeries dg hdg A x) = eulerFactorSeries dg hdg A x * eulerFactorLogDeriv dg hdg A x :=
  logDeriv_powerSeries_expand _ _ (logDeriv_multiset_geometricSeries_prod (A x))

end FunctionFieldLFunctionRoots
end G
end PadicSections
