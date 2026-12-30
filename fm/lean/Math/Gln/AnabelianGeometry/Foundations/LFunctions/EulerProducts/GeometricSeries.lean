import Mathlib
import Gln.AnabelianGeometry.Foundations.Adeles.FunctionFieldIdeles.HeckeCharacters

noncomputable section

open PowerSeries

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {R : Type} [CommRing R]

def geometricPowerSeries (a : R) : PowerSeries R := PowerSeries.mk fun n => a ^ n

theorem geometricPowerSeries_inv (a : R) : (1 - C a * X) * geometricPowerSeries a = 1 := by
  ext n
  rcases n with _ | n
  · simp [geometricPowerSeries, sub_mul]
  · simp [geometricPowerSeries, sub_mul, mul_assoc, coeff_succ_X_mul, pow_succ', coeff_one]

theorem logDeriv_powerSeries_mul {f g u v : PowerSeries R} (hf : X * derivative (R := R) f = f * u)
    (hg : X * derivative (R := R) g = g * v) : X * derivative (R := R) (f * g) = (f * g) * (u + v) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination f * hg + g * hf

theorem logDeriv_geometricSeries (a : R) :
    X * derivative (R := R) (geometricPowerSeries a) = geometricPowerSeries a * (C a * X * geometricPowerSeries a) := by
  have h := congrArg (derivative (R := R)) (geometricPowerSeries_inv a)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  simp at h
  linear_combination (X * geometricPowerSeries a) * h - (X * derivative (R := R) (geometricPowerSeries a)) * geometricPowerSeries_inv a

theorem coeff_X_mul_derivative₂ (F : PowerSeries R) (n : ℕ) :
    coeff n (X * derivative (R := R) F) = (n : R) * coeff n F := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

def geometricSeriesProd (A : Multiset R) : PowerSeries R := (A.map geometricPowerSeries).prod

def geometricLogDerivSum (A : Multiset R) : PowerSeries R := (A.map fun a => C a * X * geometricPowerSeries a).sum

theorem geometricSeriesProd_coeff (A : Multiset R) (k : ℕ) : coeff k (geometricSeriesProd A) = hC A k := rfl

theorem logDeriv_multiset_geometricSeries_prod (A : Multiset R) : X * derivative (R := R) (geometricSeriesProd A) = geometricSeriesProd A * geometricLogDerivSum A := by
  induction A using Multiset.induction_on with
  | empty => simp [geometricSeriesProd, geometricLogDerivSum]
  | cons a A ih =>
    simp only [geometricSeriesProd, geometricLogDerivSum, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at ih ⊢
    exact logDeriv_powerSeries_mul (logDeriv_geometricSeries a) ih

theorem geometricLogDerivSum_coeff (A : Multiset R) (m : ℕ) :
    coeff m (geometricLogDerivSum A) = if m = 0 then 0 else (A.map fun a => a ^ m).sum := by
  rw [geometricLogDerivSum, map_multiset_sum, Multiset.map_map]
  rcases m with _ | m
  · simp [mul_assoc]
  · simp [mul_assoc, coeff_succ_X_mul, geometricPowerSeries, pow_succ']

theorem logDeriv_powerSeries_expand (k : ℕ) (hk : k ≠ 0) {f u : PowerSeries R}
    (hf : X * derivative (R := R) f = f * u) :
    X * derivative (R := R) (expand k hk f) = expand k hk f * ((k : PowerSeries R) * expand k hk u) := by
  have h1 := congrArg (expand k hk) hf
  rw [map_mul, map_mul, expand_X] at h1
  have h2 : derivative (R := R) (expand k hk f) =
      expand k hk (derivative (R := R) f) * ((k : PowerSeries R) * X ^ (k - 1)) := by
    rw [expand_apply, expand_apply, derivative_subst (HasSubst.X_pow hk), Derivation.leibniz_pow]
    simp [nsmul_eq_mul]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [h2]
  simp only [Nat.add_sub_cancel]
  linear_combination ((j + 1 : ℕ) : PowerSeries R) * h1

theorem logDeriv_powerSeries_finset_prod {ι : Type} [DecidableEq ι] (S : Finset ι) (f u : ι → PowerSeries R)
    (h : ∀ i ∈ S, X * derivative (R := R) (f i) = f i * u i) :
    X * derivative (R := R) (∏ i ∈ S, f i) = (∏ i ∈ S, f i) * ∑ i ∈ S, u i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact logDeriv_powerSeries_mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

end FunctionFieldLFunctionRoots
end G
end PadicSections
