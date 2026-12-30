import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.HoweVectors

open Matrix Polynomial

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
namespace Matrices
open Howe

variable {n : ℕ} {f g : ℕ → ℤ[X]}
def mat (n : ℕ) (f : ℕ → ℤ[X]) : Matrix (Fin n) (Fin n) ℤ := of fun i k => (f i).coeff (n - 1 - k)

theorem mat_shift (f : ℕ → ℤ[X]) : mat n f * shift ℤ n = mat n fun i => X * f i := by
  ext i k
  rw [mul_apply]
  by_cases h : k.val + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, h⟩ (fun b _ hb => by simp [shift, show b.val ≠ k + 1 from fun e => hb (Fin.ext e)]) (by simp)]
    simp [shift, mat, show n - 1 - k = n - 1 - (k + 1) + 1 by omega]
  · rw [Finset.sum_eq_zero fun b _ => by simp [shift, show b.val ≠ k + 1 by omega]]
    simp [mat, show n - 1 - k = 0 by omega]

theorem mat_pow (f : ℕ → ℤ[X]) (j : ℕ) : mat n f * (1 + shift ℤ n) ^ j = mat n fun i => (X + 1) ^ j * f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_add, mul_one, mat_shift]
    ext i k
    simp only [mat, Matrix.add_apply, of_apply, ← coeff_add]
    congr 1; ring

theorem row_eq {A : Matrix (Fin n) (Fin n) ℤ} {i : Fin n} (r : ℤ[X]) (h : f i = X ^ n * r + ∑ j, C (A i j) * g j) : mat n f i = (A * mat n g) i := by
  ext k
  have := k.2
  simp only [mat, mul_apply, of_apply, h, coeff_add, coeff_X_pow_mul', finsetSum_coeff, coeff_C_mul]
  rw [ite_eq_right (by omega), zero_add]

theorem exists_uni (h : ∀ i < n, (f i).Monic ∧ (f i).natDegree = n - 1 - i) : ∃ ξ : GL (Fin n) ℤ, ξ.val = mat n f ∧ Uni ξ ∧ sup 0 ξ = ∑ i ∈ Finset.range n, (f i).nextCoeff := by
  have u : ∀ i k : Fin n, k ≤ i → mat n f i k = if i = k then 1 else 0 := fun i k hk => by
    split_ifs with e
    · rw [← e, mat, of_apply, ← (h i i.2).2]; exact (h i i.2).1
    · exact coeff_eq_zero_of_natDegree_lt (by rw [(h i i.2).2]; have := Fin.val_ne_of_ne e; omega)
  refine ⟨GeneralLinearGroup.mk'' (mat n f) ?_, rfl, u, ?_⟩
  · rw [det_of_isUpperTriangular fun i k hk => (u i k hk.le).trans (ite_eq_right hk.ne')]
    simp [u]
  rw [← Fin.sum_univ_eq_sum_range fun i => (f i).nextCoeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nextCoeff, (h i i.2).2]
  split_ifs with e
  · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)
  · rw [Finset.sum_eq_single ⟨i + 1, by omega⟩ (fun k _ hk => ite_eq_right fun e => hk (Fin.ext e.2.symm)) (by simp), ite_eq_left (by simp)]
    rfl

def cf (n j : ℕ) : ℤ := ((X - 1 : ℤ[X]) ^ n).coeff j
def quo (n j : ℕ) : ℤ[X] := (divX^[j] ((X - 1) ^ n)).comp (X + 1)

theorem coeff_iter (p : ℤ[X]) (j e : ℕ) : (divX^[j] p).coeff e = p.coeff (e + j) := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', coeff_divX, ih]; congr 1; omega

theorem quo_zero : quo n 0 = X ^ n := by simp [quo]
theorem quo_succ (j : ℕ) : (X + 1) * quo n (j + 1) = quo n j - C (cf n j) := by
  rw [quo, quo, Function.iterate_succ_apply', eq_sub_iff_add_eq]
  conv_rhs => rw [← divX_mul_X_add (divX^[j] _), coeff_iter, zero_add]
  simp [cf, mul_comm]

theorem quo_sum (j : ℕ) : (X + 1) ^ j * quo n j = X ^ n - ∑ r ∈ Finset.range j, C (cf n r) * (X + 1) ^ r := by
  induction j with
  | zero => simp [quo_zero]
  | succ j ih => rw [pow_succ, mul_assoc, quo_succ, mul_sub, ih, Finset.sum_range_succ]; ring

theorem monic_U : (X + 1 : ℤ[X]).Monic := monic_X_add_C 1
theorem deg_U : (X + 1 : ℤ[X]).natDegree = 1 := natDegree_X_add_C 1
theorem next_U : (X + 1 : ℤ[X]).nextCoeff = 1 := nextCoeff_X_add_C 1
theorem next_X (j : ℕ) : (X ^ j : ℤ[X]).nextCoeff = 0 := by rw [monic_X.nextCoeff_pow]; simp [nextCoeff]

theorem quo_monic {j : ℕ} (hj : j ≤ n) : (quo n j).Monic ∧ (quo n j).natDegree = n - j ∧ (quo n j).nextCoeff = if j = n then 0 else -(j : ℤ) := by
  induction j with
  | zero => simp [quo_zero, next_X]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have a : (quo n (j + 1)).Monic := monic_U.of_mul_monic_left (by
      rw [quo_succ]; exact h1.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 (by omega))))
    have b : (quo n (j + 1)).natDegree = n - (j + 1) := by
      have := monic_U.natDegree_mul a
      rw [quo_succ, natDegree_sub_C, deg_U] at this; omega
    refine ⟨a, b, ?_⟩
    split_ifs with e
    · rw [nextCoeff, ite_eq_left (by omega)]
    · have := monic_U.nextCoeff_mul a
      rw [quo_succ, next_U, nextCoeff, natDegree_sub_C, ite_eq_right (by omega), coeff_sub, coeff_C_of_ne_zero (by omega), ← nextCoeff_of_natDegree_pos (by omega), h3, ite_eq_right (by omega)] at this
      push_cast; omega

theorem cf_succ_self (m : ℕ) : cf (m + 1) m = -(m + 1) := by
  have h : (X - C 1 : ℤ[X]).Monic := monic_X_sub_C 1
  have := h.nextCoeff_pow (m + 1)
  rw [nextCoeff_X_sub_C, nextCoeff, h.natDegree_pow, natDegree_X_sub_C] at this
  simpa [cf] using this

end Matrices
open Matrices Howe in
theorem s_matrices : St_matrices := by
  intro n m le
  let f : ℕ → ℤ[X] := fun i => if i < m + 1 then quo n (i + 1) else X ^ (n - 1 - i)
  let g : ℕ → ℤ[X] := fun i => if i < m + 1 then (X + 1) ^ (m - i) else (X + 1) ^ (m + 1) * X ^ (n - 1 - i)
  let g' : ℕ → ℤ[X] := fun i => (X + 1) ^ min (m + 1) (n - 1 - i) * X ^ (n - 1 - (i + (m + 1)))
  have hf : ∀ i < n, (f i).Monic ∧ (f i).natDegree = n - 1 - i := fun i hi => by
    simp only [f]; split_ifs
    · exact ⟨(quo_monic hi).1, (quo_monic hi).2.1.trans (by omega)⟩
    · simp
  obtain ⟨ξ, e1, u1, s1⟩ := exists_uni hf
  obtain ⟨ξ', e2, u2, s2⟩ := exists_uni (n := n) (f := g') fun i hi => ⟨(monic_U.pow _).mul (monic_X_pow _), by
    rw [(monic_U.pow _).natDegree_mul (monic_X_pow _), monic_U.natDegree_pow, deg_U, natDegree_X_pow]; omega⟩
  obtain ⟨h₀, e0⟩ : IsUnit (-(shift ℤ (m + 1) - 1) ^ n) := ((IsNilpotent.isUnit_sub_one ⟨m + 1, by ext i j; rw [shift_pow, ite_eq_right (by omega)]; rfl⟩).pow n).neg
  have a0 : ∀ i j, h₀.val i j = if j ≤ i then -cf n (i - j) else 0 := fun i j => by
    have := aeval_shift (R := ℤ) (-(X - 1) ^ n) i j
    simpa [e0, cf] using this
  refine ⟨ξ, ξ', h₀, u1, u2, e0, ?_, fun i k => ?_, fun i k h => ?_, ?_⟩
  · have : ξ.val * (1 + shift ℤ n) ^ (m + 1) = (up le h₀).val * mat n g := by
      rw [e1, mat_pow]
      funext i
      by_cases hi : i.val < m + 1
      · refine row_eq ((X + 1) ^ (m - i)) ?_
        have : ∑ j : Fin n, C ((up le h₀).val i j) * g j = ∑ j ∈ Finset.range (i + 1), C (-cf n (i - j)) * (X + 1) ^ (m - j) := by
          rw [← Finset.inter_eq_right.2 (Finset.range_mono (show i.val + 1 ≤ n from i.2)), ← Finset.sum_ite_mem, Finset.sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [up_apply, a0, g, Fin.le_def, Finset.mem_range, Fin.ext_iff]
          split_ifs <;> first | omega | simp
        simp only [f, hi, ite_true]
        rw [this, show m + 1 = m - i + (i + 1) by omega, pow_add, mul_assoc, quo_sum, mul_sub, mul_comm, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_range_reflect]
        refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
        rw [Finset.mem_range] at hj
        rw [show m - j = m - i + (i - j) by omega, pow_add]
        simp only [add_tsub_cancel_right, map_neg]; ring
      · refine row_eq 0 ?_
        simp only [up_apply, hi, false_and, dite_false, ite_mul, apply_ite C, map_one, map_zero, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp only [f, g, hi, ite_false, mul_zero, zero_add]
    rw [Units.val_mul, mul_assoc, mul_assoc, this, map_inv, Units.inv_mul_cancel_left, e2]
    funext i
    refine (row_eq 0 ?_).symm
    rw [Finset.sum_eq_single ⟨(i + (m + 1)) % n, Nat.mod_lt _ (by omega)⟩ (fun k _ hk => by rw [cycle, of_apply, ite_eq_right fun e => hk (Fin.ext e)]; simp) (by simp)]
    simp only [cycle, of_apply, ite_true, g, g', map_one, one_mul, mul_zero, zero_add]
    by_cases h : i + (m + 1) < n
    · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega), min_eq_left (by omega)]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega), min_eq_right (by omega), show n - 1 - (i + (m + 1)) = 0 by omega, pow_zero, mul_one]
      congr 1; omega
  · let τ : Matrix (Fin n) (Fin n) ℤ := shift ℤ n - 1 + of fun i k : Fin n => if k.val + 1 = n then -cf n i else 0
    have : (ξ.val * shift ℤ n) (i.castLE le) = (τ * ξ.val) (i.castLE le) := by
      rw [e1, mat_shift]
      refine row_eq (if i.val = 0 then 1 else 0) ?_
      have l1 : f (n - 1) = 1 := (hf _ (by omega)).1.natDegree_eq_zero.1 ((hf _ (by omega)).2.trans (by omega))
      have b1 : X ^ n * (if i.val = 0 then 1 else 0) + ∑ j : Fin n, C (shift ℤ n (i.castLE le) j) * f j = quo n i := by
        split_ifs with h
        · simp [shift, h, quo_zero]
        · rw [Finset.sum_eq_single ⟨i - 1, by omega⟩ (fun k _ hk => by rw [shift, of_apply, ite_eq_right fun e => hk (Fin.ext (by simp at e ⊢; omega))]; simp) (by simp)]
          simp [shift, f, show i.val - 1 + 1 = i by omega, show i.val ≤ m + 1 by omega]
      have b2 : ∑ j : Fin n, C (if j.val + 1 = n then -cf n i else 0) * f j = -C (cf n i) := by
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩ (fun k _ hk => by rw [ite_eq_right fun e => hk (Fin.ext (by simp; omega))]; simp) (by simp), ite_eq_left (by simp; omega), l1]
        simp
      have b3 : ∑ j : Fin n, C ((1 : Matrix _ _ ℤ) (i.castLE le) j) * f j = f i := by simp [one_apply, apply_ite C, ite_mul]
      simp only [τ, Matrix.add_apply, Matrix.sub_apply, of_apply, map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Fin.val_castLE, b2, b3]
      rw [show f i = quo n (i + 1) from ite_eq_left i.2]
      linear_combination quo_succ (n := n) i - b1
    rw [mul_apply, this, ← mul_apply, Units.mul_inv_cancel_right]
    simp [τ, shift, a0, one_apply]
  · rw [mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : k < b
    · rw [uni_inv u1 b k hb.le, ite_eq_right hb.ne', mul_zero]
    · rw [mul_apply, Finset.sum_eq_zero fun a _ => ?_, zero_mul]
      by_cases ha : a < i
      · rw [u1 i a ha.le, ite_eq_right ha.ne', zero_mul]
      · simp [shift, show a.val ≠ b + 1 by omega]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    have t1 : sup 0 ξ = (if d = 0 then (m + 1 : ℤ) else 0) - ∑ i ∈ Finset.range (m + 1), ((i : ℤ) + 1) := by
      rw [s1, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range d) fun i _ => by simp [f, next_X, show ¬ m + 1 + i ≤ m by omega], Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl (g := fun i : ℕ => -((i : ℤ) + 1)) fun i hi => ?_, Finset.sum_neg_distrib]
      · simp only [f, Nat.lt_succ_self, ite_true, (quo_monic le).2.2, left_eq_add]
        split_ifs <;> push_cast <;> ring
      · rw [Finset.mem_range] at hi
        simp only [f]
        rw [ite_eq_left (by omega), (quo_monic (by omega)).2.2, ite_eq_right (by omega)]; simp
    have t2 : sup 0 ξ' = d * (m + 1) + ∑ i ∈ Finset.range (m + 1), ((m : ℤ) - i) := by
      have : ∀ i, (g' i).nextCoeff = min (m + 1) (m + 1 + d - 1 - i : ℕ) := fun i => by
        rw [(monic_U.pow _).nextCoeff_mul (monic_X_pow _), monic_U.nextCoeff_pow, next_U, next_X]; simp
      simp only [s2, this]
      rw [show Finset.range (m + 1 + d) = Finset.range (d + (m + 1)) by rw [add_comm], Finset.sum_range_add]
      congr 1
      · rw [Finset.sum_congr rfl (g := fun _ => (m + 1 : ℤ)) fun i hi => by rw [Finset.mem_range] at hi; omega]; simp
      · exact Finset.sum_congr rfl fun i hi => by rw [Finset.mem_range] at hi; omega
    have t3 : ∑ i ∈ Finset.range (m + 1), ((m : ℤ) - i) + ∑ i ∈ Finset.range (m + 1), ((i : ℤ) + 1) = (m + 1) * (m + 1) := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => (m + 1 : ℤ)) fun i _ => by ring]; simp
    rw [t1, t2, a0]
    by_cases h : d = 0
    · subst h; simp [cf_succ_self] at t3 ⊢; linear_combination t3
    · simp [h] at t3 ⊢; linear_combination t3

end GeneralLinearForms.Pairs
