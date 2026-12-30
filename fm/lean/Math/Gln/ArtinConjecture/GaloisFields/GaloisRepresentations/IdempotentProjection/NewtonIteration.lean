import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IdempotentProjection.PolynomialIdealPowers
set_option autoImplicit false
open scoped Matrix Classical
open ArtinGalois.Lift Polynomial ArtinGaloisProofs.B3proj
noncomputable section
namespace ArtinGaloisProofs.NewtonIdempotentProjection
variable {n : ℕ} {A : Type} [CommRing A]

theorem eb_mul_self : eb n A * eb n A = eb n A := by
  unfold eb
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> simp

def nq (q : A[X]) : ℕ → A[X]
  | 0 => q
  | k + 1 => 3 * nq q k ^ 2 - 2 * nq q k ^ 3

theorem dvd_nq_sq_sub_self (q : A[X]) : ∀ k, (nq q 0 ^ 2 - nq q 0) ^ (2 ^ k) ∣ nq q k ^ 2 - nq q k
  | 0 => by simp
  | k + 1 => by
    have h : nq q (k + 1) ^ 2 - nq q (k + 1) = (nq q k ^ 2 - nq q k) ^ 2 * (4 * (nq q k ^ 2 - nq q k) - 3) := by
      simp only [nq]; ring
    rw [h, show 2 ^ (k + 1) = 2 ^ k * 2 from pow_succ 2 k, pow_mul]
    exact (pow_dvd_pow_of_dvd (dvd_nq_sq_sub_self q k) 2).mul_right _

theorem nq_succ_sub_nq (q : A[X]) (k : ℕ) : nq q (k + 1) - nq q k = -((nq q k ^ 2 - nq q k) * (2 * nq q k - 1)) := by
  simp only [nq]; ring

theorem pow_dvd_newton_iterate_sub (q : A[X]) (l : ℕ) : ∀ k, l ≤ k → (nq q 0 ^ 2 - nq q 0) ^ (2 ^ l) ∣ nq q k - nq q l := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hlk ih =>
    have e : nq q (k + 1) - nq q l = (nq q (k + 1) - nq q k) + (nq q k - nq q l) := by ring
    rw [e, nq_succ_sub_nq]
    refine dvd_add (Dvd.dvd.neg_right ?_) ih
    exact ((pow_dvd_pow _ (Nat.pow_le_pow_right two_pos hlk)).trans (dvd_nq_sq_sub_self q k)).mul_right _

theorem smodEq_smul_top_iff_sub_mem {I : Ideal A} {x y : A} : x ≡ y [SMOD (I • ⊤ : Submodule A A)] ↔ x - y ∈ I := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem coeff_mod_high {Φ P : A[X]} (hΦ : Φ.Monic) {j : ℕ} (hj : Φ.natDegree ≤ j) : (P %ₘ Φ).coeff j = 0 := by
  by_cases h1 : Φ = 1
  · subst h1; simp [modByMonic_one]
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_modByMonic_lt P hΦ h1).trans_le hj)

end ArtinGaloisProofs.NewtonIdempotentProjection
