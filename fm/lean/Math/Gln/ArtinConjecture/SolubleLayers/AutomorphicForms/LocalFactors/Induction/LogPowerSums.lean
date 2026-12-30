import Mathlib
namespace ArtinSoluble.X.D10.InducedFactors
open Polynomial

def Log (P : ℂ[X]) (c : ℕ → ℂ) : Prop :=
  P ≠ 0 ∧ ∃ L : PowerSeries ℂ, (∀ m > 0, L.coeff m = c m) ∧ L * (P : PowerSeries ℂ) = -PowerSeries.X * (P.derivative : PowerSeries ℂ)

variable {P Q : ℂ[X]} {c d : ℕ → ℂ} {ι : Type}

theorem Log.unique (h : Log P c) (k : Log P d) {m} (pos : 0 < m) : c m = d m := by
  obtain ⟨⟨n, L, a, b⟩, -, L', a', b'⟩ := And.intro h k
  rw [← a m pos, ← a' m pos, mul_right_cancel₀ (mt coe_eq_zero_iff.1 n) (b.trans b'.symm)]

theorem Log.multiset {P : ι → ℂ[X]} {c : ι → ℕ → ℂ} (s : Multiset ι) (h : ∀ i ∈ s, Log (P i) (c i)) :
    Log (s.map P).prod fun m => (s.map (c · m)).sum := by
  induction s using Multiset.induction with
  | empty => exact ⟨by simp, 0, by simp, by simp⟩
  | cons i s ih =>
    obtain ⟨⟨n, L, a, b⟩, n', L', a', b'⟩ := (Multiset.forall_mem_cons.1 h).imp_right ih
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨mul_ne_zero n n', L + L', fun m h => by rw [map_add, a m h, a' m h], ?_⟩
    simp only [derivative_mul, coe_mul, coe_add]
    linear_combination b * (((s.map P).prod : ℂ[X]) : PowerSeries ℂ) + b' * (P i : PowerSeries ℂ)

theorem Log.prod {P : ι → ℂ[X]} {c : ι → ℕ → ℂ} (s : Finset ι) (h : ∀ i ∈ s, Log (P i) (c i)) : Log (∏ i ∈ s, P i) fun m => ∑ i ∈ s, c i m :=
  .multiset s.1 h

theorem log_one (b : ℂ) {k : ℕ} (pos : 0 < k) : Log (1 - C b * X ^ k) fun m => if k ∣ m then k * b ^ (m / k) else 0 := by
  have := congrArg (fun f => PowerSeries.expand k pos.ne' (PowerSeries.rescale b f)) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
  simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X, PowerSeries.expand_C, PowerSeries.expand_X] at this
  refine ⟨fun e => by simpa [pos.ne'] using congrArg (eval 0) e,
    PowerSeries.C (k : ℂ) * (PowerSeries.expand k pos.ne' (PowerSeries.rescale b (.mk 1)) - 1), fun m h => ?_, ?_⟩
  · rw [PowerSeries.coeff_C_mul]; simp [PowerSeries.coeff_expand, h.ne']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 pos
  simp only [derivative_sub, derivative_one, derivative_C_mul, derivative_X_pow, coe_sub, coe_mul, coe_pow, coe_C, coe_X, coe_one, coe_zero,
    Nat.add_sub_cancel]
  linear_combination PowerSeries.C ((k + 1 : ℕ) : ℂ) * this

theorem log_roots (a : Multiset ℂ) (y : ℂ) {k : ℕ} (pos : 0 < k) : Log ((a.map fun b => 1 - C (y * b) * X).prod.comp (X ^ k))
    fun m => if k ∣ m then k * (y ^ (m / k) * (a.map (· ^ (m / k))).sum) else 0 := by
  convert Log.multiset a fun b _ => log_one (y * b) pos using 1
  · simp [multiset_prod_comp]
  · funext m; split_ifs <;> simp [mul_pow, Multiset.sum_map_mul_left]

theorem size_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin m) (Fin m) ℂ} (a : IsUnit A) (b : IsUnit B)
    (h : ∀ k > 0, (A ^ k).trace = (B ^ k).trace) : n = m := by
  have e (P : ℂ[X]) : P.coeff 0 * (n - m) = (aeval A P).trace - (aeval B P).trace := by
    simp [aeval_eq_sum_range, Finset.sum_range_succ', h, mul_sub]
  simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_eq_sign_charpoly_coeff, isUnit_iff_ne_zero, mul_ne_zero_iff] at a b
  simpa [Matrix.aeval_self_charpoly, a.2, b.2, sub_eq_zero] using e (A.charpoly * B.charpoly)

end ArtinSoluble.X.D10.InducedFactors
