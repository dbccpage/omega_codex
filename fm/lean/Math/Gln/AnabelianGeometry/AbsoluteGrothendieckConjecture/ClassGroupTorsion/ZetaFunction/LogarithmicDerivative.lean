import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open PowerSeries
noncomputable section
variable {K : Type} [Field K]

def IsLogDerivativeSeries (A S : PowerSeries K) : Prop := constantCoeff A = 1 ∧ constantCoeff S = 0 ∧ X * d⁄dX A = S * A

def seriesWithoutConstantTerm (f : ℕ → K) : PowerSeries K := mk fun m => if m = 0 then 0 else f m

theorem constantCoeff_seriesWithoutConstantTerm (f : ℕ → K) : constantCoeff (seriesWithoutConstantTerm f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, seriesWithoutConstantTerm, coeff_mk, if_pos rfl]

theorem coeff_X_mul_derivative₄ (A : PowerSeries K) (n : ℕ) : coeff n (X * d⁄dX A) = n * coeff n A := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, mul_comm]; simp

theorem isLogDerivativeSeries_of_recurrence (a s : ℕ → K) (h0 : a 0 = 1)
    (h : ∀ n : ℕ, (n : K) * a n = ∑ m ∈ Finset.Icc 1 n, s m * a (n - m)) : IsLogDerivativeSeries (mk a) (seriesWithoutConstantTerm s) := by
  refine ⟨by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, h0], constantCoeff_seriesWithoutConstantTerm s, ?_⟩
  ext n
  rw [coeff_X_mul_derivative₄, coeff_mk, h, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (seriesWithoutConstantTerm s) * coeff j (mk a)) n,
    Finset.sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [seriesWithoutConstantTerm, add_comm]

theorem isLogDerivativeSeries_unique_left [CharZero K] {A B S : PowerSeries K} (hA : IsLogDerivativeSeries A S) (hB : IsLogDerivativeSeries B S) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hA.1, hB.1]
    have h1 := congrArg (coeff n) hA.2.2
    have h2 := congrArg (coeff n) hB.2.2
    rw [coeff_X_mul_derivative₄, coeff_mul] at h1 h2
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hn.ne' : (n : K) ≠ 0) ?_
    rw [h1, h2]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' : x.1 + x.2 = n := by simpa using hx
    rcases Nat.eq_zero_or_pos x.1 with h0 | h0
    · simp [h0, hA.2.1]
    · rw [ih x.2 (by omega)]

theorem isLogDerivativeSeries_unique_right {A S T : PowerSeries K} (hS : IsLogDerivativeSeries A S) (hT : IsLogDerivativeSeries A T) : S = T := by
  have hA : A ≠ 0 := fun h => by have := hS.1; rw [h, map_zero] at this; exact zero_ne_one this
  exact mul_right_cancel₀ hA (hS.2.2.symm.trans hT.2.2)

theorem isLogDerivativeSeries_mul {A B S T : PowerSeries K} (hA : IsLogDerivativeSeries A S) (hB : IsLogDerivativeSeries B T) : IsLogDerivativeSeries (A * B) (S + T) := by
  refine ⟨by rw [map_mul, hA.1, hB.1, one_mul], by rw [map_add, hA.2.1, hB.2.1, add_zero], ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination B * hA.2.2 + A * hB.2.2

theorem isLogDerivativeSeries_geometric (c : K) : IsLogDerivativeSeries (mk fun n => c ^ n) (seriesWithoutConstantTerm fun m => c ^ m) := by
  refine isLogDerivativeSeries_of_recurrence _ _ (pow_zero c) fun n => ?_
  rw [Finset.sum_congr rfl (g := fun _ => c ^ n) fun m hm => by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.1 hm).2]]
  simp

theorem geometric_mul_one_sub_C_mul_X (c : K) : (mk fun n => c ^ n) * (1 - C c * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, ← mul_assoc]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_mul_X, coeff_mul_C]; simp [coeff_one, pow_succ]

theorem isLogDerivativeSeries_one_sub_C_mul_X (b : K) : IsLogDerivativeSeries (1 - C b * X) (seriesWithoutConstantTerm fun m => -b ^ m) := by
  refine ⟨by simp, constantCoeff_seriesWithoutConstantTerm _, ?_⟩
  have h : (seriesWithoutConstantTerm fun m => -b ^ m) = 1 - mk fun n => b ^ n := by
    ext n; cases n <;> simp [seriesWithoutConstantTerm, coeff_one]
  have hd : d⁄dX (1 - C b * X) = -C b := by
    rw [map_sub, Derivation.leibniz]; simp
  rw [h, hd]
  linear_combination geometric_mul_one_sub_C_mul_X b

theorem seriesWithoutConstantTerm_add (f g : ℕ → K) : seriesWithoutConstantTerm f + seriesWithoutConstantTerm g = seriesWithoutConstantTerm (f + g) := by
  ext n; cases n <;> simp [seriesWithoutConstantTerm]

theorem isLogDerivativeSeries_prod (s : Multiset K) :
    IsLogDerivativeSeries (s.map fun b => 1 - C b * X).prod (seriesWithoutConstantTerm fun m => -(s.map fun b => b ^ m).sum) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, constantCoeff_seriesWithoutConstantTerm _, ?_⟩
    ext n; simp [seriesWithoutConstantTerm]
  | cons b s ih =>
    have h := isLogDerivativeSeries_mul (isLogDerivativeSeries_one_sub_C_mul_X b) ih
    rw [seriesWithoutConstantTerm_add] at h
    rw [Multiset.map_cons, Multiset.prod_cons]
    convert h using 2
    ext m; simp [add_comm]

theorem eq_of_seriesWithoutConstantTerm_eq {f g : ℕ → K} (h : seriesWithoutConstantTerm f = seriesWithoutConstantTerm g) (m : ℕ) (hm : 1 ≤ m) : f m = g m := by
  have := congrArg (coeff m) h
  rwa [seriesWithoutConstantTerm, seriesWithoutConstantTerm, coeff_mk, coeff_mk, if_neg (by omega), if_neg (by omega)] at this

end
end AbsoluteGrothendieck.ClassGroupPTorsion
