import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.StepLemmas
import Gln.ArtinConjecture.GaloisFields.LocalFields.BoundedParameters.FrobeniusExists
set_option autoImplicit false
open LocalCorrespondence
namespace ArtinGaloisProofs.bddN

theorem entry_bd {n : ℕ} (A N B : Matrix (Fin n) (Fin n) ℂ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : ∀ i k, ‖A i k‖ ≤ C) (hB : ∀ i k, ‖B i k‖ ≤ C) (hN : ∀ i k, ‖N i k‖ ≤ D) (i j : Fin n) :
    ‖(A * N * B) i j‖ ≤ n * n * (C * D * C) := by
  calc ‖(A * N * B) i j‖ = ‖∑ l, ∑ k, A i k * N k l * B l j‖ := by
        simp [Matrix.mul_apply, Finset.sum_mul]
    _ ≤ ∑ l, ∑ k, ‖A i k * N k l * B l j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => norm_sum_le _ _)
    _ ≤ ∑ _l : Fin n, ∑ _k : Fin n, C * D * C := Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => by
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (hA i k) (hN k l) (norm_nonneg _) hC) (hB l j) (norm_nonneg _)
          (mul_nonneg hC hD)
    _ = n * n * (C * D * C) := by simp [Finset.sum_const]; ring

theorem zero_of_growth {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ) (q K : ℝ) (hq : 2 ≤ q)
    (h : ∀ m : ℕ, ∀ i j, q ^ m * ‖N i j‖ ≤ K) : N = 0 := by
  ext i j
  by_contra hne
  have hpos : 0 < ‖N i j‖ := norm_pos_iff.mpr hne
  obtain ⟨m, hm⟩ := exists_nat_gt (K / ‖N i j‖)
  have h1 : (m : ℝ) ≤ q ^ m := by
    calc (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
      _ ≤ q ^ m := pow_le_pow_left₀ (by norm_num) hq m
  have h2 := h m i j
  have h3 : K < m * ‖N i j‖ := by rwa [div_lt_iff₀ hpos] at hm
  nlinarith [mul_le_mul_of_nonneg_right h1 hpos.le]

theorem q_ge (x : LocalCorrespondence.LF) : (2 : ℝ) ≤ (x.q : ℝ) := by
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  have : 2 ≤ x.q := by unfold LocalCorrespondence.LF.q; omega
  exact_mod_cast this

theorem deg_pow {x : LocalCorrespondence.LF} (w : x.W) (m : ℕ) : LocalCorrespondence.LF.deg (w ^ m) = m * LocalCorrespondence.LF.deg w := by
  simp [LocalCorrespondence.LF.deg]

theorem deg_inv' {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.deg w⁻¹ = - LocalCorrespondence.LF.deg w := by
  simp [LocalCorrespondence.LF.deg]

end ArtinGaloisProofs.bddN
