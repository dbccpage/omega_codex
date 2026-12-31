import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.AlmostAllPlaces.MultiplicationTable

noncomputable section

namespace PadicSections
namespace V

open MvPolynomial

theorem mulTableMonomial_zero_zero (R : Type*) [CommRing R] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) :
    MulTableMonomial R m c (0, 0) = 1 := by
  unfold MulTableMonomial
  simp only [pow_zero, one_mul]
  rw [← map_one (Ideal.Quotient.mk (MulTableRelations R m c)), Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem mulTableRelations_mk_X_mul_X_eq_sum (R : Type*) [CommRing R] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (i j : Fin (m + 1)) :
    Ideal.Quotient.mk (MulTableRelations R m c) (X (some i) * X (some j)) =
      ∑ k, Ideal.Quotient.mk (MulTableRelations R m c) ((c i j k).eval₂ C (X none)) *
        Ideal.Quotient.mk (MulTableRelations R m c) (X (some k)) := by
  simp only [← map_mul, ← map_sum]
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)

theorem X_pow_mul_mem_span_mulTableMonomial (R : Type*) [CommRing R] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (n : ℕ) {y : MulTableRing R m c}
    (hy : y ∈ Submodule.span R (Set.range (MulTableMonomial R m c))) :
    Ideal.Quotient.mk (MulTableRelations R m c) (X none) ^ n * y ∈
      Submodule.span R (Set.range (MulTableMonomial R m c)) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    refine Submodule.subset_span ⟨(a.1 + n, a.2), ?_⟩
    simp only [MulTableMonomial, ← map_pow, ← map_mul]
    congr 1
    ring
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

theorem C_mul_mem_span_mulTableMonomial (R : Type*) [CommRing R] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (a : R) (y : MulTableRing R m c)
    (hy : y ∈ Submodule.span R (Set.range (MulTableMonomial R m c))) :
    Ideal.Quotient.mk (MulTableRelations R m c) (C a) * y ∈
      Submodule.span R (Set.range (MulTableMonomial R m c)) := by
  have h : Ideal.Quotient.mk (MulTableRelations R m c) (C a) = algebraMap R _ a := rfl
  rw [h, ← Algebra.smul_def]
  exact Submodule.smul_mem _ a hy

theorem polynomial_mul_mem_span_mulTableMonomial (R : Type*) [CommRing R] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (p : Polynomial R) :
    ∀ y ∈ Submodule.span R (Set.range (MulTableMonomial R m c)),
      Ideal.Quotient.mk (MulTableRelations R m c) (p.eval₂ C (X none)) * y ∈
        Submodule.span R (Set.range (MulTableMonomial R m c)) := by
  induction p using Polynomial.induction_on with
  | C a => intro y hy; rw [Polynomial.eval₂_C]; exact C_mul_mem_span_mulTableMonomial R m c a y hy
  | add p q hp hq =>
    intro y hy; rw [Polynomial.eval₂_add, map_add, add_mul]; exact add_mem (hp y hy) (hq y hy)
  | monomial n a _ =>
    intro y hy
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow,
      mul_assoc]
    exact C_mul_mem_span_mulTableMonomial R m c a _ (X_pow_mul_mem_span_mulTableMonomial R m c (n + 1) hy)

theorem omega_mul_mem_span_mulTableMonomial (R : Type*) [CommRing R] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (j : Fin (m + 1))
    {y : MulTableRing R m c} (hy : y ∈ Submodule.span R (Set.range (MulTableMonomial R m c))) :
    Ideal.Quotient.mk (MulTableRelations R m c) (X (some j)) * y ∈
      Submodule.span R (Set.range (MulTableMonomial R m c)) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    have e : Ideal.Quotient.mk (MulTableRelations R m c) (X (some j)) * MulTableMonomial R m c a =
        Ideal.Quotient.mk (MulTableRelations R m c) (X none) ^ a.1 *
          Ideal.Quotient.mk (MulTableRelations R m c) (X (some a.2) * X (some j)) := by
      simp only [MulTableMonomial, ← map_pow, ← map_mul]
      congr 1
      ring
    rw [e, mulTableRelations_mk_X_mul_X_eq_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun k _ => X_pow_mul_mem_span_mulTableMonomial R m c a.1 ?_
    refine polynomial_mul_mem_span_mulTableMonomial R m c _ _ (Submodule.subset_span ⟨(0, k), ?_⟩)
    simp [MulTableMonomial]
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

theorem mem_span_mulTableMonomial (R : Type*) [CommRing R] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) (q : MulTableRing R m c) :
    q ∈ Submodule.span R (Set.range (MulTableMonomial R m c)) := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (Ideal.Quotient.mk _ (C a)), ← mulTableMonomial_zero_zero R m c]
    exact C_mul_mem_span_mulTableMonomial R m c a _ (Submodule.subset_span ⟨(0, 0), rfl⟩)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul, mul_comm]
    cases v with
    | none => simpa using X_pow_mul_mem_span_mulTableMonomial R m c 1 hp
    | some j => exact omega_mul_mem_span_mulTableMonomial R m c j hp

end V
end PadicSections
