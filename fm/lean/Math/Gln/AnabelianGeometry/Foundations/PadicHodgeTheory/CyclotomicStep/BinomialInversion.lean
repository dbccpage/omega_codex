import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.TaylorShift
noncomputable section
open Classical Polynomial
namespace PadicSections.G.SectionDatumSenTheory

theorem coeff_sum_range_C_mul_X_pow₃ {R : Type*} [CommRing R] (c : ℕ → R) (L j : ℕ) (hj : j < L) :
    (∑ i ∈ Finset.range L, C (c i) * X ^ i).coeff j = c j := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range L) j c, if_pos (Finset.mem_range.2 hj)]

theorem T3a_inv {R : Type*} [CommRing R] (a : ℕ → R) (L j : ℕ) (hj : j < L) :
    a j = ∑ s ∈ Finset.range L, (∑ i ∈ Finset.range L, a i * 1 ^ (i - s) * (i.choose s : R)) *
      (-1) ^ (s - j) * (s.choose j : R) := by
  set b : ℕ → R := fun s => ∑ i ∈ Finset.range L, a i * 1 ^ (i - s) * (i.choose s : R) with hb
  have h1 : ∑ i ∈ Finset.range L, C (a i) * (X : R[X]) ^ i =
      ∑ s ∈ Finset.range L, C (b s) * (X + C (-1)) ^ s := by
    have := T3a_shift (X + C (-1) : R[X]) 1 (fun i => C (a i)) L
    rw [show (X + C (-1) + 1 : R[X]) = X by rw [map_neg, map_one]; ring] at this
    rw [this]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp [hb, map_sum]
  have h2 := T3a_shift (X : R[X]) (C (-1)) (fun s => C (b s)) L
  rw [h2] at h1
  have h3 : ∀ i, (∑ s ∈ Finset.range L, C (b s) * C (-1) ^ (s - i) * ((s.choose i : ℕ) : R[X])) =
      C (∑ s ∈ Finset.range L, b s * (-1) ^ (s - i) * (s.choose i : R)) := by
    intro i; simp [map_sum]
  simp only [h3] at h1
  calc a j = (∑ i ∈ Finset.range L, C (a i) * (X : R[X]) ^ i).coeff j :=
        (coeff_sum_range_C_mul_X_pow₃ _ L j hj).symm
    _ = _ := by rw [h1, coeff_sum_range_C_mul_X_pow₃ _ L j hj]

end PadicSections.G.SectionDatumSenTheory
