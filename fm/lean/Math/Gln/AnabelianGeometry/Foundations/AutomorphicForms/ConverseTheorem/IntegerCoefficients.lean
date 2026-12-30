import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
variable {Om A : Type} [Field Om] [CommRing A] [Algebra Om A]

def zc (S : PowerSeries A) (i : ℤ) : A := if 0 ≤ i then PowerSeries.coeff i.toNat S else 0

theorem zc_natCast_eq_coeff (S : PowerSeries A) (i : ℕ) : zc S i = PowerSeries.coeff i S := by simp [zc]
theorem intCoeff_of_neg₂ (S : PowerSeries A) {i : ℤ} (h : i < 0) : zc S i = 0 := by simp [zc, not_le.mpr h]
theorem zc_C_mul_eq_mul (a : A) (S : PowerSeries A) (i : ℤ) : zc (PowerSeries.C a * S) i = a * zc S i := by
  unfold zc; split_ifs <;> simp
theorem zc_X_pow_mul (S : PowerSeries A) (m : ℕ) (i : ℤ) : zc (PowerSeries.X ^ m * S) i = zc S (i - m) := by
  unfold zc
  by_cases h : 0 ≤ i
  · rw [if_pos h, PowerSeries.coeff_X_pow_mul']
    by_cases h2 : m ≤ i.toNat
    · rw [if_pos h2, if_pos (by omega)]; congr 2; omega
    · rw [if_neg h2, if_neg (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem poly_zero_of_inf (p : A[X]) (h : {T : Om | p.eval (algebraMap Om A T) = 0}.Infinite) : p = 0 := by
  ext i
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff Om]
  intro l
  let q : Om[X] := ∑ j ∈ p.support, monomial j (l (p.coeff j))
  have hq : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine h.mono fun T hT => ?_
    have := congrArg l hT
    rw [eval_eq_sum, Polynomial.sum, map_sum, map_zero] at this
    simp only [Set.mem_setOf_eq, IsRoot, q, eval_finset_sum, eval_monomial]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_pow, mul_comm (p.coeff j), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have := congrArg (fun r => r.coeff i) hq
  simp only [q, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', coeff_zero] at this
  split_ifs at this with hi
  · exact this
  · rw [notMem_support_iff.mp hi, map_zero]

theorem eval_reflect (p : A[X]) (E : ℕ) (h : p.natDegree ≤ E) (T : Om) (hT : T ≠ 0) :
    (reflect E p).eval (algebraMap Om A T) = algebraMap Om A (T ^ E) * p.eval (algebraMap Om A T⁻¹) := by
  letI : Invertible (algebraMap Om A T⁻¹) := ⟨algebraMap Om A T, by rw [← map_mul]; simp [hT], by rw [← map_mul]; simp [hT]⟩
  have := eval₂_reflect_mul_pow (RingHom.id A) (algebraMap Om A T⁻¹) E p h
  rw [eval₂_id, eval₂_id] at this
  change eval (algebraMap Om A T) _ * _ = _ at this
  rw [← this, mul_left_comm, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hT]; simp

theorem zc_reflect_eq_zc_sub (p : A[X]) (E : ℕ) (h : p.natDegree ≤ E) (i : ℤ) :
    zc ((reflect E p : A[X]) : PowerSeries A) i = zc (p : PowerSeries A) (E - i) := by
  by_cases h0 : i < 0
  · rw [intCoeff_of_neg₂ _ h0, zc, if_pos (by omega), coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega)]
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h0)
    rw [zc_natCast_eq_coeff, coeff_coe, coeff_reflect]
    by_cases h1 : i ≤ E
    · rw [revAt_le h1, ← Nat.cast_sub h1, zc_natCast_eq_coeff, coeff_coe]
    · rw [revAt_eq_self_of_lt (by omega), intCoeff_of_neg₂ _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem cancel_one (P : A[X]) (hP : P.coeff 0 = 1) {S S' : PowerSeries A} (h : S * P = S' * P) : S = S' := by
  have : IsUnit (P : PowerSeries A) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp [hP]
  exact this.mul_left_injective h

theorem le_main (M M' : PowerSeries A) (N P N' : A[X]) (e : ℕ) (a : ℤ) (hP : P.coeff 0 = 1)
    (h1 : PowerSeries.X ^ e * M = (N : PowerSeries A)) (h2 : M' * (P : PowerSeries A) = (N' : PowerSeries A))
    (h : {T : Om | T ≠ 0 ∧ N.eval (algebraMap Om A T) * P.eval (algebraMap Om A T⁻¹) =
      algebraMap Om A (T ^ ((e : ℤ) + a)) * N'.eval (algebraMap Om A T⁻¹)}.Infinite) (j : ℤ) : zc M j = zc M' (a - j) := by
  obtain ⟨E, m, hE, hm⟩ : ∃ E m : ℕ, N.natDegree ≤ E ∧ (E : ℤ) = m + e + a :=
    ⟨N.natDegree + (e + a).toNat, (N.natDegree + (e + a).toNat - e - a).toNat, by omega, by omega⟩
  have h3 : reflect E N * P - X ^ m * N' = 0 := by
    apply poly_zero_of_inf (Om := Om)
    refine (h.image (f := fun T => T⁻¹) inv_injective.injOn).mono ?_
    rintro _ ⟨T, ⟨hT, hh⟩, rfl⟩
    simp only [Set.mem_setOf_eq, eval_sub, eval_mul, eval_pow, eval_X]
    rw [eval_reflect _ _ hE _ (inv_ne_zero hT), inv_inv, mul_assoc, hh, ← mul_assoc, ← map_mul, ← map_pow, sub_eq_zero]
    congr 2
    rw [← zpow_natCast, ← zpow_natCast, inv_zpow', inv_zpow', ← zpow_add₀ hT]; congr 1; omega
  have h4 : ((reflect E N : A[X]) : PowerSeries A) = PowerSeries.X ^ m * M' := by
    apply cancel_one P hP
    rw [mul_assoc, h2]
    have := congrArg (fun p : A[X] => (p : PowerSeries A)) (sub_eq_zero.mp h3)
    simpa using this
  have h5 := zc_reflect_eq_zc_sub N E hE (E - e - j)
  rw [h4, ← h1, zc_X_pow_mul, zc_X_pow_mul] at h5
  convert h5.symm using 2 <;> omega

theorem le_conv (M M' : PowerSeries A) (a : ℤ) (h : ∀ j, zc M j = zc M' (a - j)) :
    ∃ p p' : A[X], M = p ∧ M' = p' ∧ ∀ T : Om, T ≠ 0 →
      p.eval (algebraMap Om A T) = algebraMap Om A (T ^ a) * p'.eval (algebraMap Om A T⁻¹) := by
  by_cases ha : a < 0
  · refine ⟨0, 0, ?_, ?_, by simp⟩
    · ext i; rw [← zc_natCast_eq_coeff, h, intCoeff_of_neg₂ _ (by omega)]; simp
    · ext i; rw [← zc_natCast_eq_coeff, show (i : ℤ) = a - (a - i) by ring, ← h, intCoeff_of_neg₂ _ (by omega)]; simp
  obtain ⟨E, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
  have h1 : M' = (PowerSeries.trunc (E + 1) M' : A[X]) := by
    ext i
    rw [coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hi
    · rfl
    · rw [← zc_natCast_eq_coeff, show (i : ℤ) = E - (E - i) by ring, ← h, intCoeff_of_neg₂ _ (by omega)]
  have hd : (PowerSeries.trunc (E + 1) M').natDegree ≤ E := Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _)
  refine ⟨reflect E (PowerSeries.trunc (E + 1) M'), _, ?_, h1, fun T hT => ?_⟩
  · ext i; rw [← zc_natCast_eq_coeff, ← zc_natCast_eq_coeff, zc_reflect_eq_zc_sub _ _ hd, ← h1, h]
  · rw [eval_reflect _ _ hd _ hT, zpow_natCast]

def sg (c : Om) (d : ℕ) (hd : d ≠ 0) : PowerSeries A →+* PowerSeries A :=
  (PowerSeries.expand d hd).toRingHom.comp (PowerSeries.rescale (algebraMap Om A c))

theorem sg_coe_eq_comp (c : Om) (d : ℕ) (hd : d ≠ 0) (p : A[X]) :
    sg c d hd (p : PowerSeries A) = (p.comp (C (algebraMap Om A c) * X ^ d) : A[X]) := by
  have hC : ∀ a : A, sg c d hd (PowerSeries.C a) = PowerSeries.C a := fun a => by
    have : PowerSeries.rescale (algebraMap Om A c) (PowerSeries.C a) = PowerSeries.C a := by
      ext i; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with h <;> simp [h]
    simp [sg, this, PowerSeries.expand_C]
  have hX : sg c d hd (PowerSeries.X : PowerSeries A) = PowerSeries.C (algebraMap Om A c) * PowerSeries.X ^ d := by
    simp [sg, PowerSeries.rescale_X, PowerSeries.expand_C]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => rw [← C_mul_X_pow_eq_monomial]; simp [hC, hX, mul_pow]

theorem zc_mul_expand_eq_finsum (L S : PowerSeries A) (d : ℕ) (hd : d ≠ 0) (i : ℤ) :
    zc (L * PowerSeries.expand d hd S) i = ∑ᶠ n : ℕ, zc L (i - n * d) * PowerSeries.coeff n S := by
  have hd' : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  by_cases h0 : i < 0
  · rw [intCoeff_of_neg₂ _ h0, finsum_eq_zero_of_forall_eq_zero]
    intro n; rw [intCoeff_of_neg₂ _ (by have : (0:ℤ) ≤ n * d := by positivity
                                        omega), zero_mul]
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h0)
  rw [zc_natCast_eq_coeff, mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    finsum_eq_sum_of_support_subset (s := (Finset.range (i + 1)).filter fun n => n * d ≤ i)]
  · symm
    refine Finset.sum_bij_ne_zero (fun n _ _ => n * d) ?_ ?_ ?_ ?_
    · intro n hn _; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
    · intro a _ _ b _ _ h; exact Nat.eq_of_mul_eq_mul_right hd' h
    · intro b hb hne
      by_cases hdv : d ∣ b
      · obtain ⟨n, rfl⟩ := hdv
        simp only [Finset.mem_range] at hb
        have : n ≤ d * n := Nat.le_mul_of_pos_left _ hd'
        refine ⟨n, by simp only [Finset.mem_filter, Finset.mem_range]; rw [mul_comm]; omega, ?_, mul_comm _ _⟩
        rw [PowerSeries.coeff_expand_mul] at hne
        rwa [← Nat.cast_mul, ← Nat.cast_sub (by rw [mul_comm]; omega), zc_natCast_eq_coeff, mul_comm, mul_comm n]
      · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hdv] at hne; simp at hne
    · intro n hn _
      simp only [Finset.mem_filter] at hn
      rw [← Nat.cast_mul, ← Nat.cast_sub hn.2, zc_natCast_eq_coeff, mul_comm, mul_comm n, PowerSeries.coeff_expand_mul]
  · intro n hn
    simp only [Function.mem_support] at hn
    have h2 : n * d ≤ i := by
      by_contra hc
      apply hn; rw [intCoeff_of_neg₂, zero_mul]; have : (i : ℤ) < (n * d : ℕ) := by exact_mod_cast not_le.mp hc
      push_cast at this; omega
    have : n ≤ n * d := Nat.le_mul_of_pos_right _ hd'
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]; omega
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
