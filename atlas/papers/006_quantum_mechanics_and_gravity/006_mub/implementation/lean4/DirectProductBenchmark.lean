import Model
import GlobalGapWitness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# MUB.DirectProductBenchmark (`BENCH-DIRECT-PRODUCT`)

Formalizes the sharp direct tensor-product benchmark (`Δ₆ ≤ 1/18`) from
`atlas/papers/006_quantum_mechanics_and_gravity/006_mub/research/quantitative-gap/direct-product-replay.md` and
`atlas/papers/006_quantum_mechanics_and_gravity/006_mub/notes/what_remains.md`:
1. Explicit 4 tetrahedral qubit bases `A_tetra` and 4 mutually unbiased qutrit bases `Q_mub`,
   forming `B_prod r := ThreeTensor.tensorMatrix (A_tetra r) (Q_mub r)`.
2. `B_prod_unitary`, `B_prod_cross_normSq`, exact counts `tetra_qutrit_probability_counts`
   (`108` entries at `1/9` and `108` entries at `2/9`), `tetra_qutrit_discrepancy_eq_one_eighteenth`,
   and `delta6_le_one_eighteenth : ∀ δ : ℚ, 1 / 18 ≤ δ → ¬ GlobalGapWitness δ`.
3. Spectral-free `3 × 3` Bloch-Gram Cauchy–Schwarz sharpness proof
   `direct_product_discrepancy_ge_one_eighteenth`: every quadruple of direct-product
   bases in a common `ℂ² ⊗ ℂ³` factorization has at least one cross overlap differing
   from `1/6` by `≥ 1/18`.

All theorems are proved unconditionally using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MUB

open scoped BigOperators ComplexConjugate
open MUBN6Full

noncomputable section

-- ============================================================================
-- Section 1: Tetrahedral Qubit Quadruple A_tetra & Qutrit MUB Quadruple Q_mub
-- ============================================================================

private lemma sqrt3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact_mod_cast h.ne'

private lemma sqrt3_sq : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

private lemma sqrt2_sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

private lemma omega_pow_normSq (k : ℕ) : Complex.normSq (omega ^ k) = 1 := by
  simp [map_pow, omega_normSq]

/-- Standard-aligned tetrahedral qubit basis `k ∈ Fin 3` (unitarily equivalent to
the tetrahedral Bloch axes `[[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]] / √3` paired with `I_2`). -/
def qubitTetra (k : Fin 3) : ThreeTensor.MatrixTwo :=
  let s3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
  let s23 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹
  !![s3, s23; omega ^ k.val * s23, -(omega ^ k.val * s3)]

/-- Four tetrahedral qubit bases `![1, qubitTetra 0, qubitTetra 1, qubitTetra 2]`. -/
def A_tetra : Fin 4 → ThreeTensor.MatrixTwo :=
  ![1, qubitTetra 0, qubitTetra 1, qubitTetra 2]

private lemma inv_sqrt3_mul_self :
    star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ = (1 / 3 : ℂ) := by
  have hstar : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
  rw [hstar, ← mul_inv, ← sq, sqrt3_sq]
  simp

private lemma s23_mul_self :
    star (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (2 / 3 : ℂ) := by
  have h2 : star ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simp
  have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
  rw [star_mul', h2, h3]
  calc
    _ = ((Real.sqrt 2 : ℂ) ^ 2) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) := by ring
    _ = 2 * (1 / 3 : ℂ) := by rw [sqrt2_sq]; simpa using inv_sqrt3_mul_self
    _ = (2 / 3 : ℂ) := by ring

private lemma star_omega_pow_mul_self (k : ℕ) :
    star (omega ^ k) * (omega ^ k) = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, omega_pow_normSq]
  norm_num

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma qubitTetra_unitary (k : Fin 3) :
    (qubitTetra k).conjTranspose * qubitTetra k = 1 := by
  have hsq3 : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (1 / 3 : ℂ) := by
    rw [← mul_inv, ← sq, sqrt3_sq]; simp
  have h23 : (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
      (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (2 / 3 : ℂ) := by
    calc
      _ = ((Real.sqrt 2 : ℂ) ^ 2) * (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) := by ring
      _ = 2 * (1 / 3 : ℂ) := by rw [sqrt2_sq, hsq3]
      _ = (2 / 3 : ℂ) := by ring
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl <;>
    simp only [qubitTetra, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, Matrix.one_apply, ↓reduceIte, Fin.reduceEq]
  · have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
    have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
    simp only [star_mul', h2, h3]
    calc
      _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) +
          (star (omega ^ (k : ℕ)) * omega ^ (k : ℕ)) *
            (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ *
              (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) := by ring
      _ = 1 := by rw [hsq3, h23, star_omega_pow_mul_self]; norm_num
  · have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
    have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
    simp only [star_mul', h2, h3]
    calc
      _ = ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            (1 - star (omega ^ (k : ℕ)) * omega ^ (k : ℕ)) := by ring
      _ = 0 := by rw [star_omega_pow_mul_self]; ring
  · have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
    have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
    simp only [star_mul', star_neg, h2, h3]
    calc
      _ = ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            (1 - star (omega ^ (k : ℕ)) * omega ^ (k : ℕ)) := by ring
      _ = 0 := by rw [star_omega_pow_mul_self]; ring
  · have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
    have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
    simp only [star_mul', star_neg, h2, h3]
    calc
      _ = (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ *
            (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) +
          (star (omega ^ (k : ℕ)) * omega ^ (k : ℕ)) *
            (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) := by ring
      _ = 1 := by rw [hsq3, h23, star_omega_pow_mul_self]; norm_num

theorem A_tetra_unitary (r : Fin 4) : (A_tetra r).conjTranspose * A_tetra r = 1 := by
  fin_cases r
  · change (1 : ThreeTensor.MatrixTwo).conjTranspose * 1 = 1
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  · change (qubitTetra 0).conjTranspose * qubitTetra 0 = 1; exact qubitTetra_unitary 0
  · change (qubitTetra 1).conjTranspose * qubitTetra 1 = 1; exact qubitTetra_unitary 1
  · change (qubitTetra 2).conjTranspose * qubitTetra 2 = 1; exact qubitTetra_unitary 2

private lemma one_add_two_omega_normSq : Complex.normSq (1 + 2 * omega) = 3 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj]
  simp only [map_add, map_mul, map_one, map_ofNat, omega_conj]
  ring_nf
  norm_num [omega_cube]
  linear_combination 2 * omega_sum

private lemma one_add_two_omega_sq_normSq : Complex.normSq (1 + 2 * omega ^ 2) = 3 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, omega_conj]
  ring_nf
  norm_num [omega_cube, omega_four, omega_six]
  linear_combination 2 * omega_sum

private lemma two_add_omega_normSq : Complex.normSq (2 + omega) = 3 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj]
  simp only [map_add, map_ofNat, omega_conj]
  ring_nf
  norm_num [omega_cube]
  linear_combination 2 * omega_sum

private lemma two_add_omega_sq_normSq : Complex.normSq (2 + omega ^ 2) = 3 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj]
  simp only [map_add, map_pow, map_ofNat, omega_conj]
  ring_nf
  norm_num [omega_cube, omega_four, omega_six]
  linear_combination 2 * omega_sum

private lemma one_sub_omega_normSq : Complex.normSq (1 - omega) = 3 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj]
  simp only [map_sub, map_one, omega_conj]
  ring_nf
  norm_num [omega_cube]
  linear_combination -omega_sum

private lemma one_sub_omega_sq_normSq : Complex.normSq (1 - omega ^ 2) = 3 := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj]
  simp only [map_sub, map_pow, map_one, omega_conj]
  ring_nf
  norm_num [omega_cube, omega_four, omega_six]
  linear_combination -omega_sum

theorem A_tetra_cross_normSq (r s : Fin 4) (hrs : r ≠ s) (i j : Fin 2) :
    Complex.normSq (((A_tetra r).conjTranspose * A_tetra s) i j) =
      if i = j then (1 : ℝ) / 3 else (2 : ℝ) / 3 := by
  have hs3 : Complex.normSq (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (1 : ℝ) / 3 := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs23 : Complex.normSq (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (2 : ℝ) / 3 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num), hs3]
    norm_num
  have hs3_sq_norm : Complex.normSq (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) =
      (1 : ℝ) / 9 := by
    rw [Complex.normSq_mul, hs3]; norm_num
  have hs23_norm : Complex.normSq ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = (2 : ℝ) / 9 := by
    rw [Complex.normSq_mul, hs23, hs3]; norm_num
  have hs3_star : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
  have h12 : ∀ a b : Fin 2, Complex.normSq (((qubitTetra 0).conjTranspose * qubitTetra 1) a b) =
      if a = b then (1 : ℝ) / 3 else (2 : ℝ) / 3 := by
    intro a b
    rcases fin2_eq_zero_or_one a with rfl | rfl <;> rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      simp only [qubitTetra, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, mul_one, hs3_star]
    · have heq : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ +
          star ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            (omega * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹))) =
          (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (1 + 2 * omega) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_mul', h2, h3]
        calc
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
                (1 + ((Real.sqrt 2 : ℂ) ^ 2) * omega) := by ring
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (1 + 2 * omega) := by
              rw [sqrt2_sq]
      simp only [↓reduceIte]
      rw [heq, Complex.normSq_mul, hs3_sq_norm, one_add_two_omega_normSq]; norm_num
    · have heq : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) +
          star ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            -(omega * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) =
          ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            (1 - omega) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_mul', h2, h3]; ring
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [heq, Complex.normSq_mul, hs23_norm, one_sub_omega_normSq]; norm_num
    · have heq : (star ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ +
          star (-((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (omega * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹))) =
          ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            (1 - omega) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_mul', star_neg, h2, h3]; ring
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [heq, Complex.normSq_mul, hs23_norm, one_sub_omega_normSq]; norm_num
    · have heq : (star ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) +
          star (-((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * -(omega * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) =
          (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (2 + omega) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_mul', star_neg, h2, h3]
        calc
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
                (((Real.sqrt 2 : ℂ) ^ 2) + omega) := by ring
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (2 + omega) := by
              rw [sqrt2_sq]
      simp only [↓reduceIte]
      rw [heq, Complex.normSq_mul, hs3_sq_norm, two_add_omega_normSq]; norm_num
  have h13 : ∀ a b : Fin 2, Complex.normSq (((qubitTetra 0).conjTranspose * qubitTetra 2) a b) =
      if a = b then (1 : ℝ) / 3 else (2 : ℝ) / 3 := by
    intro a b
    rcases fin2_eq_zero_or_one a with rfl | rfl <;> rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      simp only [qubitTetra, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.of_apply, Fin.val_zero, Fin.val_two, pow_zero, one_mul, mul_one, hs3_star]
    · have heq : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ +
          star ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            (omega ^ 2 * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹))) =
          (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (1 + 2 * omega ^ 2) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_mul', h2, h3]
        calc
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
                (1 + ((Real.sqrt 2 : ℂ) ^ 2) * omega ^ 2) := by ring
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (1 + 2 * omega ^ 2) := by
              rw [sqrt2_sq]
      simp only [↓reduceIte]
      rw [heq, Complex.normSq_mul, hs3_sq_norm, one_add_two_omega_sq_normSq]; norm_num
    · have heq : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) +
          star ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            -(omega ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) =
          ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            (1 - omega ^ 2) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_mul', h2, h3]; ring
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [heq, Complex.normSq_mul, hs23_norm, one_sub_omega_sq_normSq]; norm_num
    · have heq : (star ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ +
          star (-((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (omega ^ 2 * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹))) =
          ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            (1 - omega ^ 2) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_mul', star_neg, h2, h3]; ring
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [heq, Complex.normSq_mul, hs23_norm, one_sub_omega_sq_normSq]; norm_num
    · have heq : (star ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) +
          star (-((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * -(omega ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) =
          (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (2 + omega ^ 2) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_mul', star_neg, h2, h3]
        calc
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
                (((Real.sqrt 2 : ℂ) ^ 2) + omega ^ 2) := by ring
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (2 + omega ^ 2) := by
              rw [sqrt2_sq]
      simp only [↓reduceIte]
      rw [heq, Complex.normSq_mul, hs3_sq_norm, two_add_omega_sq_normSq]; norm_num
  have h23 : ∀ a b : Fin 2, Complex.normSq (((qubitTetra 1).conjTranspose * qubitTetra 2) a b) =
      if a = b then (1 : ℝ) / 3 else (2 : ℝ) / 3 := by
    intro a b
    have hstar : star omega * omega ^ 2 = omega := by
      rw [Complex.star_def, omega_conj]
      calc omega ^ 2 * omega ^ 2 = omega ^ 3 * omega := by ring
      _ = omega := by rw [omega_cube]; ring
    rcases fin2_eq_zero_or_one a with rfl | rfl <;> rcases fin2_eq_zero_or_one b with rfl | rfl <;>
      simp only [qubitTetra, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.of_apply, Fin.val_one, Fin.val_two, pow_one, hs3_star]
    · have heq : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ +
          star (omega * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) *
            (omega ^ 2 * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹))) =
          (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (1 + 2 * omega) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_mul', star_mul', h2, h3]
        calc
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
                (1 + ((Real.sqrt 2 : ℂ) ^ 2) * (star omega * omega ^ 2)) := by ring
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (1 + 2 * omega) := by
              rw [sqrt2_sq, hstar]
      simp only [↓reduceIte]
      rw [heq, Complex.normSq_mul, hs3_sq_norm, one_add_two_omega_normSq]; norm_num
    · have heq : (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) +
          star (omega * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) *
            -(omega ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) =
          ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            (1 - omega) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_mul', star_mul', h2, h3]
        calc
          _ = ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
                (1 - star omega * omega ^ 2) := by ring
          _ = _ := by rw [hstar]
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [heq, Complex.normSq_mul, hs23_norm, one_sub_omega_normSq]; norm_num
    · have heq : (star ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ +
          star (-(omega * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) *
            (omega ^ 2 * ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹))) =
          ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            (1 - omega) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_neg, star_mul', star_mul', h2, h3]
        calc
          _ = ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
                (1 - star omega * omega ^ 2) := by ring
          _ = _ := by rw [hstar]
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [heq, Complex.normSq_mul, hs23_norm, one_sub_omega_normSq]; norm_num
    · have heq : (star ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
            ((Real.sqrt 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) +
          star (-(omega * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) * -(omega ^ 2 * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹)) =
          (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (2 + omega) := by
        have h2 : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by simp
        have h3 : star (((Real.sqrt 3 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ)⁻¹ := by simp
        rw [star_neg, star_mul', star_mul', h2, h3]
        calc
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
                (((Real.sqrt 2 : ℂ) ^ 2) + star omega * omega ^ 2) := by ring
          _ = (((Real.sqrt 3 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * (2 + omega) := by
              rw [sqrt2_sq, hstar]
      simp only [↓reduceIte]
      rw [heq, Complex.normSq_mul, hs3_sq_norm, two_add_omega_normSq]; norm_num
  have h0k : ∀ (k : Fin 3) (a b : Fin 2),
      Complex.normSq (((1 : ThreeTensor.MatrixTwo).conjTranspose * qubitTetra k) a b) =
        if a = b then (1 : ℝ) / 3 else (2 : ℝ) / 3 := by
    intro k a b
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
    fin_cases a <;> fin_cases b <;>
      simp [qubitTetra, hs3, hs23, omega_pow_normSq]
  fin_cases r <;> fin_cases s
  · exact (hrs rfl).elim
  · change Complex.normSq (((1 : ThreeTensor.MatrixTwo).conjTranspose * qubitTetra 0) i j) = _
    exact h0k 0 i j
  · change Complex.normSq (((1 : ThreeTensor.MatrixTwo).conjTranspose * qubitTetra 1) i j) = _
    exact h0k 1 i j
  · change Complex.normSq (((1 : ThreeTensor.MatrixTwo).conjTranspose * qubitTetra 2) i j) = _
    exact h0k 2 i j
  · rw [ThreeSmall.cross_normSq_swap]
    change Complex.normSq (((1 : ThreeTensor.MatrixTwo).conjTranspose * qubitTetra 0) j i) = _
    simpa [eq_comm] using h0k 0 j i
  · exact (hrs rfl).elim
  · change Complex.normSq (((qubitTetra 0).conjTranspose * qubitTetra 1) i j) = _
    exact h12 i j
  · change Complex.normSq (((qubitTetra 0).conjTranspose * qubitTetra 2) i j) = _
    exact h13 i j
  · rw [ThreeSmall.cross_normSq_swap]
    change Complex.normSq (((1 : ThreeTensor.MatrixTwo).conjTranspose * qubitTetra 1) j i) = _
    simpa [eq_comm] using h0k 1 j i
  · rw [ThreeSmall.cross_normSq_swap]
    change Complex.normSq (((qubitTetra 0).conjTranspose * qubitTetra 1) j i) = _
    simpa [eq_comm] using h12 j i
  · exact (hrs rfl).elim
  · change Complex.normSq (((qubitTetra 1).conjTranspose * qubitTetra 2) i j) = _
    exact h23 i j
  · rw [ThreeSmall.cross_normSq_swap]
    change Complex.normSq (((1 : ThreeTensor.MatrixTwo).conjTranspose * qubitTetra 2) j i) = _
    simpa [eq_comm] using h0k 2 j i
  · rw [ThreeSmall.cross_normSq_swap]
    change Complex.normSq (((qubitTetra 0).conjTranspose * qubitTetra 2) j i) = _
    simpa [eq_comm] using h13 j i
  · rw [ThreeSmall.cross_normSq_swap]
    change Complex.normSq (((qubitTetra 1).conjTranspose * qubitTetra 2) j i) = _
    simpa [eq_comm] using h23 j i
  · exact (hrs rfl).elim

/-- Fourth qutrit MUB `G3'` (`u_{2,b}(x) = ω^(2x^2 + bx)`). -/
def G3' : ThreeSmall.Sq 3 :=
  fun i j => (![1, omega ^ 2, omega ^ 2] : Fin 3 → ℂ) i * ThreeSmall.H3 i j

private lemma G3'_gram : G3'.conjTranspose * G3' = (3 : ℂ) • (1 : ThreeSmall.Sq 3) := by
  rw [← ThreeSmall.H3_gram]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hphase : conj ((![1, omega ^ 2, omega ^ 2] : Fin 3 → ℂ) k) *
      ((![1, omega ^ 2, omega ^ 2] : Fin 3 → ℂ) k) = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self]
    fin_cases k <;> simp [omega_normSq]
  change conj (((![1, omega ^ 2, omega ^ 2] : Fin 3 → ℂ) k) * ThreeSmall.H3 k i) *
    (((![1, omega ^ 2, omega ^ 2] : Fin 3 → ℂ) k) * ThreeSmall.H3 k j) = _
  rw [map_mul]
  calc
    _ = (conj ((![1, omega ^ 2, omega ^ 2] : Fin 3 → ℂ) k) *
        ((![1, omega ^ 2, omega ^ 2] : Fin 3 → ℂ) k)) *
        (conj (ThreeSmall.H3 k i) * ThreeSmall.H3 k j) := by ring
    _ = _ := by rw [hphase, one_mul]; simp only [starRingEnd_apply]

private lemma G3'_unit (i j : Fin 3) : Complex.normSq (G3' i j) = 1 := by
  simp only [G3', Complex.normSq_mul, ThreeSmall.H3_unit, mul_one]
  fin_cases i <;> simp [omega_normSq]

private lemma omega_sq_reduce : omega ^ 2 = -1 - omega := by
  linear_combination omega_sum

private lemma omega_pow_mod3' (n : ℕ) : omega ^ n = omega ^ (n % 3) :=
  pow_eq_pow_mod n omega_cube

private lemma H3_G3'_cross (i j : Fin 3) :
    Complex.normSq ((ThreeSmall.H3.conjTranspose * G3') i j) = 3 := by
  apply Complex.ofReal_injective
  change (Complex.normSq ((ThreeSmall.H3.conjTranspose * G3') i j) : ℂ) = 3
  rw [← Complex.mul_conj]
  fin_cases i <;> fin_cases j <;>
    simp [ThreeSmall.H3, G3', Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, map_add, map_mul, map_pow, map_one, omega_conj] <;>
    ring_nf <;> norm_num [omega_cube, omega_four, omega_five, omega_six,
      omega_pow_mod3' 7, omega_pow_mod3' 8, omega_pow_mod3' 9, omega_pow_mod3' 10,
      omega_pow_mod3' 11, omega_pow_mod3' 12, omega_pow_mod3' 13, omega_pow_mod3' 14,
      omega_pow_mod3' 15, omega_pow_mod3' 16, omega_pow_mod3' 17, omega_pow_mod3' 18,
      omega_pow_mod3' 19, omega_pow_mod3' 20, omega_pow_mod3' 21, omega_pow_mod3' 22,
      omega_pow_mod3' 23, omega_pow_mod3' 24] <;>
    simp only [omega_sq_reduce] <;> ring

private lemma G3_G3'_cross (i j : Fin 3) :
    Complex.normSq ((ThreeSmall.G3.conjTranspose * G3') i j) = 3 := by
  apply Complex.ofReal_injective
  change (Complex.normSq ((ThreeSmall.G3.conjTranspose * G3') i j) : ℂ) = 3
  rw [← Complex.mul_conj]
  fin_cases i <;> fin_cases j <;>
    simp [ThreeSmall.G3, ThreeSmall.H3, G3', Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_three, map_add, map_mul, map_pow, map_one, omega_conj] <;>
    ring_nf <;> norm_num [omega_cube, omega_four, omega_five, omega_six,
      omega_pow_mod3' 7, omega_pow_mod3' 8, omega_pow_mod3' 9, omega_pow_mod3' 10,
      omega_pow_mod3' 11, omega_pow_mod3' 12, omega_pow_mod3' 13, omega_pow_mod3' 14,
      omega_pow_mod3' 15, omega_pow_mod3' 16, omega_pow_mod3' 17, omega_pow_mod3' 18,
      omega_pow_mod3' 19, omega_pow_mod3' 20, omega_pow_mod3' 21, omega_pow_mod3' 22,
      omega_pow_mod3' 23, omega_pow_mod3' 24, omega_pow_mod3' 25, omega_pow_mod3' 26,
      omega_pow_mod3' 27, omega_pow_mod3' 28, omega_pow_mod3' 29, omega_pow_mod3' 30] <;>
    simp only [omega_sq_reduce] <;> ring

/-- Complete family of 4 mutually unbiased qutrit bases in `ℂ³`. -/
def Q_mub : Fin 4 → ThreeTensor.MatrixThree :=
  ![1, ThreeSmall.normalize ThreeSmall.H3, ThreeSmall.normalize ThreeSmall.G3,
    ThreeSmall.normalize G3']

theorem Q_mub_unitary (r : Fin 4) : (Q_mub r).conjTranspose * Q_mub r = 1 := by
  fin_cases r
  · simp [Q_mub]
  · simpa [Q_mub] using ThreeSmall.normalized_gram (by decide : 0 < 3) _ ThreeSmall.H3_gram
  · simpa [Q_mub] using ThreeSmall.normalized_gram (by decide : 0 < 3) _ ThreeSmall.G3_gram
  · simpa [Q_mub] using ThreeSmall.normalized_gram (by decide : 0 < 3) _ G3'_gram

theorem Q_mub_cross_normSq (r s : Fin 4) (hrs : r ≠ s) (i j : Fin 3) :
    Complex.normSq (((Q_mub r).conjTranspose * Q_mub s) i j) = (1 : ℝ) / 3 := by
  have h03 : ∀ a b : Fin 3, Complex.normSq (((Q_mub 0).conjTranspose * Q_mub 3) a b) = 1 / 3 :=
    fun a b => by simp [Q_mub, ThreeSmall.normalized_entry_normSq, G3'_unit]
  have h13 : ∀ a b : Fin 3, Complex.normSq (((Q_mub 1).conjTranspose * Q_mub 3) a b) = 1 / 3 :=
    fun a b => by
      change Complex.normSq (((ThreeSmall.normalize ThreeSmall.H3).conjTranspose *
        ThreeSmall.normalize G3') a b) = 1 / 3
      rw [ThreeSmall.normalized_cross_normSq, H3_G3'_cross]; norm_num
  have h23 : ∀ a b : Fin 3, Complex.normSq (((Q_mub 2).conjTranspose * Q_mub 3) a b) = 1 / 3 :=
    fun a b => by
      change Complex.normSq (((ThreeSmall.normalize ThreeSmall.G3).conjTranspose *
        ThreeSmall.normalize G3') a b) = 1 / 3
      rw [ThreeSmall.normalized_cross_normSq, G3_G3'_cross]; norm_num
  fin_cases r <;> fin_cases s
  · exact (hrs rfl).elim
  · simpa [Q_mub, ThreeSmall.B] using ThreeSmall.B_cross_normSq 0 1 (by decide) i j
  · simpa [Q_mub, ThreeSmall.B] using ThreeSmall.B_cross_normSq 0 2 (by decide) i j
  · exact h03 i j
  · simpa [Q_mub, ThreeSmall.B] using ThreeSmall.B_cross_normSq 1 0 (by decide) i j
  · exact (hrs rfl).elim
  · simpa [Q_mub, ThreeSmall.B] using ThreeSmall.B_cross_normSq 1 2 (by decide) i j
  · exact h13 i j
  · simpa [Q_mub, ThreeSmall.B] using ThreeSmall.B_cross_normSq 2 0 (by decide) i j
  · simpa [Q_mub, ThreeSmall.B] using ThreeSmall.B_cross_normSq 2 1 (by decide) i j
  · exact (hrs rfl).elim
  · exact h23 i j
  · exact (ThreeSmall.cross_normSq_swap _ _ _ _).trans (h03 j i)
  · exact (ThreeSmall.cross_normSq_swap _ _ _ _).trans (h13 j i)
  · exact (ThreeSmall.cross_normSq_swap _ _ _ _).trans (h23 j i)
  · exact (hrs rfl).elim

-- ============================================================================
-- Section 2: Direct-Product Quadruple B_prod, Exact Counts, and Δ₆ ≤ 1/18
-- ============================================================================

/-- Direct tensor-product quadruple `B_prod r = A_tetra r ⊗ Q_mub r` in `ℂ⁶`. -/
def B_prod (r : Fin 4) : CMatrix :=
  ThreeTensor.tensorMatrix (A_tetra r) (Q_mub r)

theorem tetra_qutrit_orthonormal (r : Fin 4) : (B_prod r).conjTranspose * B_prod r = 1 :=
  ThreeTensor.tensor_gram (A_tetra r) (Q_mub r) (A_tetra_unitary r) (Q_mub_unitary r)

theorem B_prod_unitary (r : Fin 4) : (B_prod r).conjTranspose * B_prod r = 1 :=
  tetra_qutrit_orthonormal r

theorem B_prod_cross_normSq (r s : Fin 4) (hrs : r ≠ s) (i j : Coord) :
    Complex.normSq (((B_prod r).conjTranspose * B_prod s) i j) =
      if (ThreeTensor.coordEquiv.symm i).1 = (ThreeTensor.coordEquiv.symm j).1
      then (1 : ℝ) / 9 else (2 : ℝ) / 9 := by
  simp only [B_prod, ThreeTensor.tensor_cross, Complex.normSq_mul]
  rw [A_tetra_cross_normSq r s hrs, Q_mub_cross_normSq r s hrs]
  split_ifs <;> norm_num

theorem tetra_qutrit_probability_counts :
    ((Finset.univ : Finset (Fin 4 × Fin 4 × Coord × Coord)).filter (fun t =>
      t.1 < t.2.1 ∧
        (ThreeTensor.coordEquiv.symm t.2.2.1).1 = (ThreeTensor.coordEquiv.symm t.2.2.2).1)).card = 108 ∧
    ((Finset.univ : Finset (Fin 4 × Fin 4 × Coord × Coord)).filter (fun t =>
      t.1 < t.2.1 ∧
        (ThreeTensor.coordEquiv.symm t.2.2.1).1 ≠ (ThreeTensor.coordEquiv.symm t.2.2.2).1)).card = 108 := by
  let e : (Fin 4 × Fin 4 × Coord × Coord) ≃ (Fin 4 × Fin 4) × (Coord × Coord) :=
    ⟨fun t => ((t.1, t.2.1), t.2.2), fun p => (p.1.1, p.1.2, p.2),
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl⟩
  let s1 : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => p.1 < p.2)
  let sEq : Finset (Coord × Coord) := Finset.univ.filter (fun q =>
    (ThreeTensor.coordEquiv.symm q.1).1 = (ThreeTensor.coordEquiv.symm q.2).1)
  let sNe : Finset (Coord × Coord) := Finset.univ.filter (fun q =>
    (ThreeTensor.coordEquiv.symm q.1).1 ≠ (ThreeTensor.coordEquiv.symm q.2).1)
  have hs1 : s1.card = 6 := by decide
  have hsEq : sEq.card = 18 := by decide
  have hsNe : sNe.card = 18 := by decide
  constructor
  · have hbij : (Finset.univ.filter (fun t : Fin 4 × Fin 4 × Coord × Coord =>
        t.1 < t.2.1 ∧
          (ThreeTensor.coordEquiv.symm t.2.2.1).1 =
            (ThreeTensor.coordEquiv.symm t.2.2.2).1)).card = (s1 ×ˢ sEq).card := by
      refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [e, s1, sEq, ht.1, ht.2]
      · intro a _ b _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, s1, sNe, sEq] at hp
        simp [e, hp.1, hp.2]
    rw [hbij, Finset.card_product, hs1, hsEq]
  · have hbij : (Finset.univ.filter (fun t : Fin 4 × Fin 4 × Coord × Coord =>
        t.1 < t.2.1 ∧
          (ThreeTensor.coordEquiv.symm t.2.2.1).1 ≠
            (ThreeTensor.coordEquiv.symm t.2.2.2).1)).card = (s1 ×ˢ sNe).card := by
      refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        simp [e, s1, sNe, ht.1, ht.2]
      · intro a _ b _ h; exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, s1, sNe] at hp
        simp [e, hp.1, hp.2]
    rw [hbij, Finset.card_product, hs1, hsNe]

theorem tetra_qutrit_discrepancy_eq_one_eighteenth (r s : Fin 4) (hrs : r < s) (i j : Coord) :
    |Complex.normSq (((B_prod r).conjTranspose * B_prod s) i j) - (1 : ℝ) / 6| = (1 : ℝ) / 18 := by
  rw [B_prod_cross_normSq r s hrs.ne i j]
  split_ifs <;> norm_num

/-- Upper bound `Δ₆ ≤ 1/18`: no `GlobalGapWitness δ` can hold for `δ ≥ 1/18`. -/
theorem delta6_le_one_eighteenth {δ : ℚ} (hδ : (1 : ℚ) / 18 ≤ δ) :
    ¬ GlobalGapWitness δ := by
  intro hG
  obtain ⟨r, s, hrs, i, j, hgap⟩ := hG.2 B_prod B_prod_unitary
  rw [tetra_qutrit_discrepancy_eq_one_eighteenth r s hrs i j] at hgap
  have hδR : (1 : ℝ) / 18 ≤ (δ : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hδ
  linarith

-- ============================================================================
-- Section 3: Sharpness Over All Direct-Product Quadruples (Bloch Gram Proof)
-- ============================================================================

/-- Bloch vector `n(ψ) ∈ ℝ³` of a qubit state `ψ : Fin 2 → ℂ`. -/
def bloch (ψ : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![2 * (star (ψ 0) * ψ 1).re,
    2 * (star (ψ 0) * ψ 1).im,
    Complex.normSq (ψ 0) - Complex.normSq (ψ 1)]

private lemma bloch_normSq {ψ : Fin 2 → ℂ}
    (hψ : Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 1) :
    ∑ k : Fin 3, (bloch ψ k) ^ 2 = 1 := by
  rw [Complex.normSq_apply, Complex.normSq_apply] at hψ
  have h2v : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ => rfl
  simp only [Fin.sum_univ_three, bloch, Matrix.cons_val_zero, Matrix.cons_val_one, h2v,
    Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  have hsq : ((ψ 0).re * (ψ 0).re + (ψ 0).im * (ψ 0).im +
      ((ψ 1).re * (ψ 1).re + (ψ 1).im * (ψ 1).im)) ^ 2 = 1 := by
    rw [hψ]; norm_num
  linarith [show (2 * ((ψ 0).re * (ψ 1).re - -(ψ 0).im * (ψ 1).im)) ^ 2 +
      (2 * ((ψ 0).re * (ψ 1).im + -(ψ 0).im * (ψ 1).re)) ^ 2 +
      ((ψ 0).re * (ψ 0).re + (ψ 0).im * (ψ 0).im -
        ((ψ 1).re * (ψ 1).re + (ψ 1).im * (ψ 1).im)) ^ 2 =
      ((ψ 0).re * (ψ 0).re + (ψ 0).im * (ψ 0).im +
        ((ψ 1).re * (ψ 1).re + (ψ 1).im * (ψ 1).im)) ^ 2 by ring]

private lemma bloch_overlap {ψ φ : Fin 2 → ℂ}
    (hψ : Complex.normSq (ψ 0) + Complex.normSq (ψ 1) = 1)
    (hφ : Complex.normSq (φ 0) + Complex.normSq (φ 1) = 1) :
    2 * Complex.normSq (star (ψ 0) * φ 0 + star (ψ 1) * φ 1) =
      1 + ∑ k : Fin 3, bloch ψ k * bloch φ k := by
  rw [Complex.normSq_apply, Complex.normSq_apply] at hψ hφ
  have h2v : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ => rfl
  simp only [Fin.sum_univ_three, bloch, Matrix.cons_val_zero, Matrix.cons_val_one, h2v,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  have h1 : ((ψ 0).re * (ψ 0).re + (ψ 0).im * (ψ 0).im +
      ((ψ 1).re * (ψ 1).re + (ψ 1).im * (ψ 1).im)) *
      ((φ 0).re * (φ 0).re + (φ 0).im * (φ 0).im +
        ((φ 1).re * (φ 1).re + (φ 1).im * (φ 1).im)) = 1 := by
    rw [hψ, hφ]; norm_num
  linarith [show 2 *
      ((((ψ 0).re * (φ 0).re - -(ψ 0).im * (φ 0).im) +
        ((ψ 1).re * (φ 1).re - -(ψ 1).im * (φ 1).im)) *
       (((ψ 0).re * (φ 0).re - -(ψ 0).im * (φ 0).im) +
        ((ψ 1).re * (φ 1).re - -(ψ 1).im * (φ 1).im)) +
       (((ψ 0).re * (φ 0).im + -(ψ 0).im * (φ 0).re) +
        ((ψ 1).re * (φ 1).im + -(ψ 1).im * (φ 1).re)) *
       (((ψ 0).re * (φ 0).im + -(ψ 0).im * (φ 0).re) +
        ((ψ 1).re * (φ 1).im + -(ψ 1).im * (φ 1).re))) =
      ((ψ 0).re * (ψ 0).re + (ψ 0).im * (ψ 0).im +
        ((ψ 1).re * (ψ 1).re + (ψ 1).im * (ψ 1).im)) *
      ((φ 0).re * (φ 0).re + (φ 0).im * (φ 0).im +
        ((φ 1).re * (φ 1).re + (φ 1).im * (φ 1).im)) +
      ((2 * ((ψ 0).re * (ψ 1).re - -(ψ 0).im * (ψ 1).im)) *
        (2 * ((φ 0).re * (φ 1).re - -(φ 0).im * (φ 1).im)) +
       (2 * ((ψ 0).re * (ψ 1).im + -(ψ 0).im * (ψ 1).re)) *
        (2 * ((φ 0).re * (φ 1).im + -(φ 0).im * (φ 1).re)) +
       ((ψ 0).re * (ψ 0).re + (ψ 0).im * (ψ 0).im -
         ((ψ 1).re * (ψ 1).re + (ψ 1).im * (ψ 1).im)) *
        ((φ 0).re * (φ 0).re + (φ 0).im * (φ 0).im -
         ((φ 1).re * (φ 1).re + (φ 1).im * (φ 1).im))) by ring]

private lemma unitary_col0_normSq {n : ℕ} [NeZero n] {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.conjTranspose * M = 1) (c : Fin n) :
    ∑ i : Fin n, Complex.normSq (M i c) = 1 := by
  have hcc : (∑ i : Fin n, star (M i c) * M i c) = 1 := by
    have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ => N c c) hM
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  apply Complex.ofReal_injective
  push_cast
  calc
    ∑ i : Fin n, (Complex.normSq (M i c) : ℂ)
        = ∑ i : Fin n, star (M i c) * M i c := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
    _ = 1 := hcc

private lemma unitary_cross_row_sum {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℂ}
    (hU : U.conjTranspose * U = 1) (hV : V.conjTranspose * V = 1) (i : Fin n) :
    ∑ j : Fin n, Complex.normSq ((U.conjTranspose * V) i j) = 1 := by
  have hprod : (U.conjTranspose * V) * (U.conjTranspose * V).conjTranspose = 1 := by
    have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
    have hV' : V * V.conjTranspose = 1 := mul_eq_one_comm.mp hV
    calc
      (U.conjTranspose * V) * (U.conjTranspose * V).conjTranspose
          = U.conjTranspose * (V * V.conjTranspose) * U := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = U.conjTranspose * U := by rw [hV', Matrix.mul_one]
      _ = 1 := hU
  have hii : (∑ j : Fin n, ((U.conjTranspose * V) i j) * star ((U.conjTranspose * V) i j)) = 1 := by
    have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ => N i i) hprod
    rw [Matrix.mul_apply] at h
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h
    exact h
  apply Complex.ofReal_injective
  push_cast
  calc
    ∑ j : Fin n, (Complex.normSq ((U.conjTranspose * V) i j) : ℂ)
        = ∑ j : Fin n, ((U.conjTranspose * V) i j) * star ((U.conjTranspose * V) i j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, Complex.mul_conj]
    _ = 1 := hii

/-- **Sharpness lower bound over all direct tensor-product quadruples**:
every quadruple `B r = A r ⊗ Q r` in a common `ℂ² ⊗ ℂ³` factorization has at least
one cross overlap differing from `1/6` by `≥ 1/18`. -/
theorem direct_product_discrepancy_ge_one_eighteenth
    (A : Fin 4 → ThreeTensor.MatrixTwo) (Q : Fin 4 → ThreeTensor.MatrixThree)
    (hA : ∀ r : Fin 4, (A r).conjTranspose * A r = 1)
    (hQ : ∀ r : Fin 4, (Q r).conjTranspose * Q r = 1) :
    ∃ r s : Fin 4, r < s ∧ ∃ i j : Coord,
      |Complex.normSq (((ThreeTensor.tensorMatrix (A r) (Q r)).conjTranspose *
          ThreeTensor.tensorMatrix (A s) (Q s)) i j) - (1 : ℝ) / 6| ≥ (1 : ℝ) / 18 := by
  let ψ : Fin 4 → Fin 2 → ℂ := fun r a => A r a 0
  have hψ : ∀ r : Fin 4, Complex.normSq (ψ r 0) + Complex.normSq (ψ r 1) = 1 := by
    intro r
    simpa [Fin.sum_univ_two, ψ] using unitary_col0_normSq (hA r) 0
  let n : Fin 4 → Fin 3 → ℝ := fun r => bloch (ψ r)
  have hn_unit : ∀ r : Fin 4, ∑ k : Fin 3, (n r k) ^ 2 = 1 := fun r => bloch_normSq (hψ r)
  set M : Fin 3 → Fin 3 → ℝ := fun k l => ∑ r : Fin 4, n r k * n r l
  have hM_trace : ∑ k : Fin 3, M k k = 4 := by
    simp only [M]
    rw [Finset.sum_comm]
    calc
      ∑ r : Fin 4, ∑ k : Fin 3, n r k * n r k
          = ∑ r : Fin 4, ∑ k : Fin 3, (n r k) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => (sq _).symm
      _ = ∑ _r : Fin 4, (1 : ℝ) := Finset.sum_congr rfl fun r _ => hn_unit r
      _ = 4 := by norm_num
  have hSum_eq : ∑ r : Fin 4, ∑ s : Fin 4, (∑ k : Fin 3, n r k * n s k) ^ 2 =
      ∑ k : Fin 3, ∑ l : Fin 3, (M k l) ^ 2 := by
    simp only [M, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  have hM_diag_sq : (16 : ℝ) / 3 ≤ ∑ k : Fin 3, (M k k) ^ 2 := by
    have hcs : (∑ k : Fin 3, M k k) ^ 2 ≤ 3 * ∑ k : Fin 3, (M k k) ^ 2 := by
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 1 - M 2 2), sq_nonneg (M 2 2 - M 0 0)]
    rw [hM_trace] at hcs
    linarith
  have hM_frob : (16 : ℝ) / 3 ≤ ∑ k : Fin 3, ∑ l : Fin 3, (M k l) ^ 2 := by
    refine le_trans hM_diag_sq (Finset.sum_le_sum fun k _ => ?_)
    exact Finset.single_le_sum (fun l _ => sq_nonneg (M k l)) (Finset.mem_univ k)
  have hSum_ge : (16 : ℝ) / 3 ≤
      ∑ r : Fin 4, ∑ s : Fin 4, (∑ k : Fin 3, n r k * n s k) ^ 2 := hSum_eq ▸ hM_frob
  have hDiag_eq : ∑ r : Fin 4, (∑ k : Fin 3, n r k * n r k) ^ 2 = 4 := by
    calc
      ∑ r : Fin 4, (∑ k : Fin 3, n r k * n r k) ^ 2
          = ∑ r : Fin 4, (1 : ℝ) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1
            calc
              ∑ k : Fin 3, n r k * n r k = ∑ k : Fin 3, (n r k) ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => (sq _).symm
              _ = 1 := hn_unit r
      _ = 4 := by norm_num
  have hOff_ge : (4 : ℝ) / 3 ≤ ∑ r : Fin 4, ∑ s : Fin 4,
      (if r = s then (0 : ℝ) else (∑ k : Fin 3, n r k * n s k) ^ 2) := by
    have hSplit : (∑ r : Fin 4, ∑ s : Fin 4, (∑ k : Fin 3, n r k * n s k) ^ 2) =
        (∑ r : Fin 4, (∑ k : Fin 3, n r k * n r k) ^ 2) +
        (∑ r : Fin 4, ∑ s : Fin 4,
          (if r = s then (0 : ℝ) else (∑ k : Fin 3, n r k * n s k) ^ 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
      have hEr : ∑ s ∈ Finset.univ.erase r, (∑ k : Fin 3, n r k * n s k) ^ 2 =
          ∑ s : Fin 4, if r = s then (0 : ℝ) else (∑ k : Fin 3, n r k * n s k) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), if_pos rfl, zero_add]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [if_neg (Finset.ne_of_mem_erase hs).symm]
      rw [hEr]
    linarith
  have hEx : ∃ r s : Fin 4, r ≠ s ∧ (1 : ℝ) / 9 ≤ (∑ k : Fin 3, n r k * n s k) ^ 2 := by
    by_contra hNo
    push Not at hNo
    have hLt : ∑ r : Fin 4, ∑ s : Fin 4,
        (if r = s then (0 : ℝ) else (∑ k : Fin 3, n r k * n s k) ^ 2) <
        ∑ r : Fin 4, ∑ s : Fin 4, (if r = s then (0 : ℝ) else (1 : ℝ) / 9) := by
      have hLe : ∀ r s : Fin 4,
          (if r = s then (0 : ℝ) else (∑ k : Fin 3, n r k * n s k) ^ 2) ≤
          (if r = s then (0 : ℝ) else (1 : ℝ) / 9) := by
        intro r s; split_ifs with h
        · rfl
        · exact (hNo r s h).le
      have hStrict : (if (0 : Fin 4) = 1 then (0 : ℝ) else (∑ k : Fin 3, n 0 k * n 1 k) ^ 2) <
          (if (0 : Fin 4) = 1 then (0 : ℝ) else (1 : ℝ) / 9) := by
        simpa using hNo 0 1 (by decide)
      refine Finset.sum_lt_sum (fun r _ => Finset.sum_le_sum fun s _ => hLe r s) ?_
      refine ⟨0, Finset.mem_univ 0, Finset.sum_lt_sum (fun s _ => hLe 0 s)
        ⟨1, Finset.mem_univ 1, hStrict⟩⟩
    have hTwelve : ∑ r : Fin 4, ∑ s : Fin 4, (if r = s then (0 : ℝ) else (1 : ℝ) / 9) = 4 / 3 := by
      simp [Fin.sum_univ_four]; norm_num
    linarith
  obtain ⟨r₀, s₀, hrs₀, hdotSq⟩ := hEx
  have hOrdered : ∃ r s : Fin 4, r < s ∧ (1 : ℝ) / 9 ≤ (∑ k : Fin 3, n r k * n s k) ^ 2 := by
    rcases lt_or_gt_of_ne hrs₀ with hlt | hgt
    · exact ⟨r₀, s₀, hlt, hdotSq⟩
    · refine ⟨s₀, r₀, hgt, ?_⟩
      simpa [mul_comm] using hdotSq
  obtain ⟨r, s, hrs, hdotSq⟩ := hOrdered
  have hAbsDot : (1 : ℝ) / 3 ≤ |∑ k : Fin 3, n r k * n s k| := by
    have h1 : ((1 : ℝ) / 3) ^ 2 ≤ |∑ k : Fin 3, n r k * n s k| ^ 2 := by
      rw [sq_abs]; linarith
    nlinarith [abs_nonneg (∑ k : Fin 3, n r k * n s k)]
  have hQubitRow : Complex.normSq (((A r).conjTranspose * A s) 0 0) +
      Complex.normSq (((A r).conjTranspose * A s) 0 1) = 1 := by
    simpa [Fin.sum_univ_two] using unitary_cross_row_sum (hA r) (hA s) 0
  have hQubit00 : 2 * Complex.normSq (((A r).conjTranspose * A s) 0 0) =
      1 + ∑ k : Fin 3, n r k * n s k := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ψ, n] using
      bloch_overlap (hψ r) (hψ s)
  have hQubitExists : ∃ j₁ : Fin 2, (2 : ℝ) / 3 ≤ Complex.normSq (((A r).conjTranspose * A s) 0 j₁) := by
    rcases le_total (0 : ℝ) (∑ k : Fin 3, n r k * n s k) with hpos | hneg
    · refine ⟨0, ?_⟩
      rw [abs_of_nonneg hpos] at hAbsDot
      linarith
    · refine ⟨1, ?_⟩
      rw [abs_of_nonpos hneg] at hAbsDot
      linarith
  obtain ⟨j₁, hj₁⟩ := hQubitExists
  have hQutritRow : ∑ j₂ : Fin 3, Complex.normSq (((Q r).conjTranspose * Q s) 0 j₂) = 1 :=
    unitary_cross_row_sum (hQ r) (hQ s) 0
  have hQutritExists : ∃ j₂ : Fin 3, (1 : ℝ) / 3 ≤ Complex.normSq (((Q r).conjTranspose * Q s) 0 j₂) := by
    by_contra hNo
    push Not at hNo
    have hSum : ∑ j₂ : Fin 3, Complex.normSq (((Q r).conjTranspose * Q s) 0 j₂) < 1 := by
      calc
        ∑ j₂ : Fin 3, Complex.normSq (((Q r).conjTranspose * Q s) 0 j₂)
            < ∑ _j₂ : Fin 3, ((1 : ℝ) / 3) :=
              Finset.sum_lt_sum (fun j₂ _ => (hNo j₂).le) ⟨0, Finset.mem_univ 0, hNo 0⟩
        _ = 1 := by simp
    linarith
  obtain ⟨j₂, hj₂⟩ := hQutritExists
  let i0 : Coord := ThreeTensor.coordEquiv (0, 0)
  let j : Coord := ThreeTensor.coordEquiv (j₁, j₂)
  have hProd : (2 : ℝ) / 9 ≤ Complex.normSq (((ThreeTensor.tensorMatrix (A r) (Q r)).conjTranspose *
      ThreeTensor.tensorMatrix (A s) (Q s)) i0 j) := by
    rw [ThreeTensor.tensor_cross, Complex.normSq_mul]
    simp only [i0, j, Equiv.symm_apply_apply]
    nlinarith [Complex.normSq_nonneg (((A r).conjTranspose * A s) 0 j₁),
      Complex.normSq_nonneg (((Q r).conjTranspose * Q s) 0 j₂)]
  refine ⟨r, s, hrs, i0, j, ?_⟩
  exact le_trans (by norm_num : (1 : ℝ) / 18 ≤ (2 : ℝ) / 9 - (1 : ℝ) / 6)
    (le_trans (by linarith) (le_abs_self _))

end

end MUB
