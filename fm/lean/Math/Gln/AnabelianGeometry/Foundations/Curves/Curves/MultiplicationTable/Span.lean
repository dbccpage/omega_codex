import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements

noncomputable section

namespace PadicSections
namespace V

open MvPolynomial

section TableRingSpan

variable {R : Type*} [CommRing R] {m : ℕ} (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R)

theorem table_quotient_mk_omega_zero : Ideal.Quotient.mk (MulTableRelations R m c) (X (some 0)) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (MulTableRelations R m c))]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_insert _ _))

theorem mulTableRelations_mk_omega_mul_omega (i j : Fin (m + 1)) :
    Ideal.Quotient.mk (MulTableRelations R m c) (X (some i)) * Ideal.Quotient.mk (MulTableRelations R m c) (X (some j)) =
      ∑ k, Ideal.Quotient.mk (MulTableRelations R m c) ((c i j k).eval₂ C (X none)) *
        Ideal.Quotient.mk (MulTableRelations R m c) (X (some k)) := by
  simp only [← map_mul, ← map_sum]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))

theorem mulTableMonomial_mem_span (a : ℕ × Fin (m + 1)) :
    MulTableMonomial R m c a ∈ Submodule.span R (Set.range (MulTableMonomial R m c)) :=
  Submodule.subset_span ⟨a, rfl⟩

theorem mulTableRelations_mk_C_mul (r : R) (y : MvPolynomial (MulTableVar m) R) :
    Ideal.Quotient.mk (MulTableRelations R m c) (C r * y) = r • Ideal.Quotient.mk (MulTableRelations R m c) y := by
  rw [Algebra.smul_def, map_mul]; rfl

theorem eval_mul_mulTableMonomial_mem_span (f : Polynomial R) (a : ℕ) (k : Fin (m + 1)) :
    Ideal.Quotient.mk (MulTableRelations R m c) (f.eval₂ C (X none)) * MulTableMonomial R m c (a, k) ∈
      Submodule.span R (Set.range (MulTableMonomial R m c)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, map_add, add_mul]; exact add_mem hp hq
  | monomial n r =>
    rw [Polynomial.eval₂_monomial]
    have h : Ideal.Quotient.mk (MulTableRelations R m c) (C r * X none ^ n) * MulTableMonomial R m c (a, k) =
        r • MulTableMonomial R m c (n + a, k) := by
      simp only [MulTableMonomial]
      rw [← map_mul, mul_assoc, mulTableRelations_mk_C_mul, pow_add, mul_assoc]
    rw [h]
    exact Submodule.smul_mem _ _ (mulTableMonomial_mem_span c _)

theorem mul_X_mem_span_mulTableMonomial (y : MulTableRing R m c) (hy : y ∈ Submodule.span R (Set.range (MulTableMonomial R m c)))
    (v : MulTableVar m) :
    y * Ideal.Quotient.mk (MulTableRelations R m c) (X v) ∈ Submodule.span R (Set.range (MulTableMonomial R m c)) := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨a, i⟩, rfl⟩ := hz
    cases v with
    | none =>
      have h : MulTableMonomial R m c (a, i) * Ideal.Quotient.mk (MulTableRelations R m c) (X none) =
          MulTableMonomial R m c (a + 1, i) := by
        simp only [MulTableMonomial]
        rw [← map_mul, pow_succ, mul_assoc, mul_assoc, mul_comm (X (some i)) (X none)]
      rw [h]; exact mulTableMonomial_mem_span c _
    | some j =>
      have h : MulTableMonomial R m c (a, i) * Ideal.Quotient.mk (MulTableRelations R m c) (X (some j)) =
          ∑ k, Ideal.Quotient.mk (MulTableRelations R m c) ((c i j k).eval₂ C (X none)) *
            MulTableMonomial R m c (a, k) := by
        simp only [MulTableMonomial, map_mul]
        rw [mul_assoc, mulTableRelations_mk_omega_mul_omega, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h]
      exact Submodule.sum_mem _ fun k _ => eval_mul_mulTableMonomial_mem_span c _ _ _
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hy

theorem span_mulTableMonomial_eq_top (R : Type*) [CommRing R] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial R) :
    Submodule.span R (Set.range (MulTableMonomial R m c)) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun y => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C r =>
    have h : Ideal.Quotient.mk (MulTableRelations R m c) (C r) = r • MulTableMonomial R m c (0, 0) := by
      rw [MulTableMonomial, pow_zero, one_mul, table_quotient_mk_omega_zero, ← mul_one (C r), mulTableRelations_mk_C_mul, map_one]
    rw [h]; exact Submodule.smul_mem _ _ (mulTableMonomial_mem_span c _)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp => rw [map_mul]; exact mul_X_mem_span_mulTableMonomial c _ hp v

end TableRingSpan

theorem tableMonomialsSpan_holds : TableMonomialsSpan.{0} := fun R _ m c => span_mulTableMonomial_eq_top R m c

end V
end PadicSections
