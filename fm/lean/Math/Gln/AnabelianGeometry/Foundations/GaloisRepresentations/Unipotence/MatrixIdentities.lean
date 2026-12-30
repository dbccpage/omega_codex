import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Matrix

variable {R : Type} [CommRing R]

theorem matrix_two_mul_add_mul_eq_trace_smul (M N : Matrix (Fin 2) (Fin 2) R) :
    M * N + N * M = trace M • N + trace N • M + (trace (M * N) - trace M * trace N) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> ring

theorem sq_eq_trace_smul_sub_det_smul_one (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 = trace M • M - det M • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two] <;> ring

theorem one_add_pow_of_sq_eq_zero (N : Matrix (Fin 2) (Fin 2) R) (hN : N ^ 2 = 0) (q : ℕ) :
    (1 + N) ^ q = 1 + (q : R) • N := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, ← sq, hN, smul_zero]
    push_cast
    rw [add_smul, one_smul]; abel

variable {E : Type} [Field E]

theorem trace_eq_zero_of_sq_eq_zero (X : Matrix (Fin 2) (Fin 2) E) (hX : X ^ 2 = 0) : trace X = 0 := by
  have hd : det X = 0 := by
    have h := congrArg det hX
    rw [det_pow] at h
    simpa using h
  have h := congrArg trace (sq_eq_trace_smul_sub_det_smul_one X)
  rw [hX, hd] at h
  simp [trace_smul, Matrix.trace_fin_two] at h
  rw [Matrix.trace_fin_two]; exact h

theorem trace_nilpotent_mul_pow_eq_zero (N B : Matrix (Fin 2) (Fin 2) E) (c : E) (hN : N ^ 2 = 0)
    (hBN : B * N = c • (N * B)) (m : ℕ) : trace (N * B ^ m) = 0 := by
  have hp : ∀ m : ℕ, B ^ m * N = c ^ m • (N * B ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, hBN, smul_mul_assoc, smul_smul, ← pow_succ, mul_assoc]
  apply trace_eq_zero_of_sq_eq_zero
  rw [sq, show N * B ^ m * (N * B ^ m) = N * (B ^ m * N) * B ^ m by simp only [mul_assoc], hp,
    mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← sq, hN]
  simp

theorem key_trace_eq_of_nilpotent_commutation [CharZero E] (N B : Matrix (Fin 2) (Fin 2) E) (q : ℕ) (hN0 : N ≠ 0)
    (hN : N ^ 2 = 0) (hBN : B * N = (q : E) • (N * B)) (hdet : det B = 1) :
    ∃ δ : E, (q : E) * δ ^ 2 = 1 ∧ trace B = δ + δ⁻¹ := by
  have htN : trace N = 0 := trace_eq_zero_of_sq_eq_zero N hN
  have hNN : N * N = 0 := by rw [← sq]; exact hN
  have polarization_condition := matrix_two_mul_add_mul_eq_trace_smul B N
  set t := trace B with ht
  set s := trace (B * N) with hs
  rw [htN, hBN, zero_smul, add_zero, mul_zero, sub_zero] at polarization_condition
  have h1 : ((q : E) + 1) • (N * B) = t • N + s • (1 : Matrix (Fin 2) (Fin 2) E) := by
    rw [add_smul, one_smul, polarization_condition]
  have hs0 : s = 0 := by
    have h2 := congrArg (fun X => N * X) h1
    simp only [mul_smul_comm, mul_add, ← mul_assoc, hNN, zero_mul, smul_zero, mul_one,
      zero_add] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_right hN0
  rw [hs0, zero_smul, add_zero] at h1
  have hq1 : (q : E) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  set δ := t / ((q : E) + 1) with hδ
  have htδ : t = ((q : E) + 1) * δ := by rw [hδ]; field_simp
  have hNB : N * B = δ • N := by
    have := congrArg (fun X => ((q : E) + 1)⁻¹ • X) h1
    simp only [smul_smul, inv_mul_cancel₀ hq1, one_smul] at this
    rw [this, hδ, div_eq_inv_mul]
  have hch := sq_eq_trace_smul_sub_det_smul_one B
  rw [hdet, one_smul] at hch
  have e1 : N * B ^ 2 = (δ ^ 2) • N := by
    rw [sq, ← mul_assoc, hNB, smul_mul_assoc, hNB, smul_smul, sq]
  have e2 : N * B ^ 2 = (t * δ - 1) • N := by
    rw [hch, mul_sub, mul_smul_comm, hNB, smul_smul, mul_one, sub_smul, one_smul]
  have e3 : (δ ^ 2 - (t * δ - 1)) • N = 0 := by rw [sub_smul, ← e1, ← e2, sub_self]
  have e4 := (smul_eq_zero.1 e3).resolve_right hN0
  have hqδ : (q : E) * δ ^ 2 = 1 := by rw [htδ] at e4; linear_combination -e4
  have hδ0 : δ ≠ 0 := by rintro h; rw [h] at hqδ; simp at hqδ
  refine ⟨δ, hqδ, ?_⟩
  rw [htδ]
  field_simp
  linear_combination hqδ

theorem trace_pow_eq_pow_add_inv_pow (B : Matrix (Fin 2) (Fin 2) E) (δ : E) (hδ : δ ≠ 0) (hdet : det B = 1)
    (ht : trace B = δ + δ⁻¹) (m : ℕ) : trace (B ^ m) = δ ^ m + δ⁻¹ ^ m := by
  have hch := sq_eq_trace_smul_sub_det_smul_one B
  rw [hdet, one_smul] at hch
  have key : ∀ n : ℕ, trace (B ^ n) = δ ^ n + δ⁻¹ ^ n ∧
      trace (B ^ (n + 1)) = δ ^ (n + 1) + δ⁻¹ ^ (n + 1) := by
    intro n
    induction n with
    | zero => refine ⟨?_, ?_⟩ <;> simp [ht]; norm_num
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : B ^ (n + 1 + 1) = trace B • B ^ (n + 1) - B ^ n := by
        rw [show n + 1 + 1 = n + 2 by ring, pow_add, hch, mul_sub, mul_smul_comm, mul_one, ← pow_succ]
      rw [e, trace_sub, trace_smul, ih.1, ih.2, ht, smul_eq_mul]
      have he : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
      linear_combination (δ ^ n + δ⁻¹ ^ n) * he
  exact (key m).1

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
