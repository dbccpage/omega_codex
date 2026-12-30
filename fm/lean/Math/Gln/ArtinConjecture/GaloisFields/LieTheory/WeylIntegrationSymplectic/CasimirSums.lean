import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.CasimirTensor
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments
open ArtinGalois.AW

variable {n : ℕ}

def ProjectionOffZeroMatrix (n : ℕ) : OddComplexMatrix n := of (ProjectionOffZeroEntry n)

lemma sum_casimirBasis_mul_mul_apply (A : OddComplexMatrix n) (i l : Fin (2 * n + 1)) : ∑ a : SymplecticCasimirIndex n, (SymplecticCasimirGenerator a * A * SymplecticCasimirGenerator a) i l =
    -(ProjectionOffZeroEntry n i l * ∑ j, ∑ k, ProjectionOffZeroEntry n j k * A j k + ∑ j, ∑ k, DegenerateAlternatingMatrix n i k * DegenerateAlternatingMatrix n l j * A j k) / 2 := by
  have e1 : ∀ a : SymplecticCasimirIndex n, (SymplecticCasimirGenerator a * A * SymplecticCasimirGenerator a) i l = ∑ j, ∑ k, SymplecticCasimirGenerator a i j * SymplecticCasimirGenerator a k l * A j k := by
    intro a; simp only [mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ j, ∑ a : SymplecticCasimirIndex n, ∑ k, SymplecticCasimirGenerator a i j * SymplecticCasimirGenerator a k l * A j k =
      ∑ k, -(ProjectionOffZeroEntry n i l * (ProjectionOffZeroEntry n j k * A j k) + DegenerateAlternatingMatrix n i k * DegenerateAlternatingMatrix n l j * A j k) / 2 := by
    intro j; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, casimir]; ring
  simp only [e2, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma sum_trace_casimirBasis_mul_apply (A : OddComplexMatrix n) (k l : Fin (2 * n + 1)) : ∑ a : SymplecticCasimirIndex n, trace (SymplecticCasimirGenerator a * A) * SymplecticCasimirGenerator a k l =
    -(∑ i, ∑ j, ProjectionOffZeroEntry n i l * ProjectionOffZeroEntry n j k * A j i + ∑ i, ∑ j, DegenerateAlternatingMatrix n i k * DegenerateAlternatingMatrix n l j * A j i) / 2 := by
  have e1 : ∀ a : SymplecticCasimirIndex n, trace (SymplecticCasimirGenerator a * A) * SymplecticCasimirGenerator a k l = ∑ i, ∑ j, SymplecticCasimirGenerator a i j * SymplecticCasimirGenerator a k l * A j i := by
    intro a; simp only [trace, diag, mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ i, ∑ a : SymplecticCasimirIndex n, ∑ j, SymplecticCasimirGenerator a i j * SymplecticCasimirGenerator a k l * A j i =
      ∑ j, -(ProjectionOffZeroEntry n i l * ProjectionOffZeroEntry n j k * A j i + DegenerateAlternatingMatrix n i k * DegenerateAlternatingMatrix n l j * A j i) / 2 := by
    intro i; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, casimir]; ring
  simp only [e2, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]

lemma trace_P (A : OddComplexMatrix n) : trace (ProjectionOffZeroMatrix n * A) = ∑ j, ∑ k, ProjectionOffZeroEntry n j k * A j k := by
  simp only [trace, diag, mul_apply, ProjectionOffZeroMatrix, of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_P_left, sum_P_left]

theorem sum_basis_mul_mul_basis (A : OddComplexMatrix n) : ∑ a : SymplecticCasimirIndex n, SymplecticCasimirGenerator a * A * SymplecticCasimirGenerator a =
    (-(1 / 2 : ℂ)) • (trace (ProjectionOffZeroMatrix n * A) • ProjectionOffZeroMatrix n - DegenerateAlternatingMatrix n * Aᵀ * DegenerateAlternatingMatrix n) := by
  ext i l
  rw [Matrix.sum_apply, sum_casimirBasis_mul_mul_apply, trace_P]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ProjectionOffZeroMatrix, of_apply, mul_apply, transpose_apply]
  have e : ∑ j, ∑ k, DegenerateAlternatingMatrix n i k * DegenerateAlternatingMatrix n l j * A j k = -∑ j, (∑ k, DegenerateAlternatingMatrix n i k * A j k) * DegenerateAlternatingMatrix n j l := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Jm_apply_swap_eq_neg l j]; ring
  rw [e]; ring

theorem sum_trace_smul_basis (A : OddComplexMatrix n) : ∑ a : SymplecticCasimirIndex n, trace (SymplecticCasimirGenerator a * A) • SymplecticCasimirGenerator a =
    (-(1 / 2 : ℂ)) • (ProjectionOffZeroMatrix n * A * ProjectionOffZeroMatrix n + DegenerateAlternatingMatrix n * Aᵀ * DegenerateAlternatingMatrix n) := by
  ext k l
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [sum_trace_casimirBasis_mul_apply]
  simp only [Matrix.add_apply, ProjectionOffZeroMatrix, of_apply, mul_apply, transpose_apply]
  have e1 : ∑ i, ∑ j, ProjectionOffZeroEntry n i l * ProjectionOffZeroEntry n j k * A j i = ∑ i, (∑ j, ProjectionOffZeroEntry n k j * A j i) * ProjectionOffZeroEntry n i l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pm_apply_comm k j]; ring
  have e2 : ∑ i, ∑ j, DegenerateAlternatingMatrix n i k * DegenerateAlternatingMatrix n l j * A j i = ∑ i, (∑ j, DegenerateAlternatingMatrix n k j * A i j) * DegenerateAlternatingMatrix n i l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Jm_apply_swap_eq_neg k j, Jm_apply_swap_eq_neg i l]; ring
  rw [e1, e2]; ring

end ArtinGaloisProofs.SymplecticWeylMoments
