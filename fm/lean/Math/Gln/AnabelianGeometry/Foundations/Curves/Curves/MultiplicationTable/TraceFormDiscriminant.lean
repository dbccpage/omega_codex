import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.MultiplicationTable.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Algebra.DedekindDomain.DiscriminantClearsDenominators

noncomputable section

namespace PadicSections
namespace V

open Polynomial

section

variable {K : Type*} [Field K] {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K}

abbrev TableRingPolynomialAlgebra (K : Type*) [Field K] (m : ℕ)
    (c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K) :
    Algebra (Polynomial K) (MulTableRing K m c) :=
  (Polynomial.aeval (R := K) (Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X none))).toRingHom.toAlgebra

theorem mulTableRelations_mk_eval_eq_aeval (p : Polynomial K) :
    Ideal.Quotient.mk (MulTableRelations K m c) (p.eval₂ MvPolynomial.C (MvPolynomial.X none)) =
      Polynomial.aeval (Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X none)) p := by
  rw [Polynomial.hom_eval₂, Polynomial.aeval_def]
  congr 1

theorem tableRing_mk_omega_zero_eq_one :
    Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some 0)) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (MulTableRelations K m c)), Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem mulTableRelations_mk_mul_eq_sum_aeval (i j : Fin (m + 1)) :
    Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some i)) *
      Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some j)) =
    ∑ k, Polynomial.aeval (Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X none)) (c i j k) *
      Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some k)) := by
  rw [← map_mul]
  simp only [← mulTableRelations_mk_eval_eq_aeval, ← map_mul, ← map_sum]
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)

end

section

variable {K : Type*} [Field K] {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K}

attribute [local instance] TableRingPolynomialAlgebra

theorem mulTableRing_smul_eq_aeval_mul (p : Polynomial K) (y : MulTableRing K m c) :
    p • y = Polynomial.aeval (Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X none)) p * y := by
  rw [Algebra.smul_def]
  rfl

theorem top_le_span_mulTableRing_omega : (⊤ : Submodule (Polynomial K) (MulTableRing K m c)) ≤
    Submodule.span (Polynomial K)
      (Set.range fun i => Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some i))) := by
  set S := Submodule.span (Polynomial K)
    (Set.range fun i => Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some i))) with hS
  have hgen : ∀ i, Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some i)) ∈ S :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  have hmul : ∀ v : MulTableVar m, ∀ s ∈ S,
      s * Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X v) ∈ S := by
    intro v s hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      cases v with
      | none =>
        have : Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some j)) *
            Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X none) =
            (Polynomial.X : Polynomial K) •
              Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some j)) := by
          rw [mulTableRing_smul_eq_aeval_mul, Polynomial.aeval_X, mul_comm]
        rw [this]
        exact S.smul_mem _ (hgen j)
      | some i =>
        simp only
        rw [mulTableRelations_mk_mul_eq_sum_aeval]
        refine S.sum_mem fun k _ => ?_
        rw [← mulTableRing_smul_eq_aeval_mul]
        exact S.smul_mem _ (hgen k)
    | zero => rw [zero_mul]; exact S.zero_mem
    | add y z _ _ hy hz => rw [add_mul]; exact S.add_mem hy hz
    | smul r y _ hy => rw [smul_mul_assoc]; exact S.smul_mem r hy
  rintro q -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  induction p using MvPolynomial.induction_on
  · rename_i a
    have : Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.C a) =
        (Polynomial.C a) • Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some 0)) := by
      rw [mulTableRing_smul_eq_aeval_mul, tableRing_mk_omega_zero_eq_one, mul_one, Polynomial.aeval_C]
      rfl
    rw [this]
    exact S.smul_mem _ (hgen 0)
  · rename_i p q hp hq
    rw [map_add]
    exact S.add_mem hp hq
  · rename_i p v hp
    rw [map_mul]
    exact hmul v _ hp

theorem linearIndependent_mulTableRing_omega (hli : LinearIndependent K (MulTableMonomial K m c)) :
    LinearIndependent (Polynomial K)
      (fun i => Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some i))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  set N := Finset.univ.sup (fun j => (g j).natDegree) + 1
  have hN : ∀ j, (g j).natDegree < N :=
    fun j => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (g j).natDegree) (Finset.mem_univ j))
  have hsum : ∑ a ∈ Finset.range N ×ˢ Finset.univ, (g a.2).coeff a.1 • MulTableMonomial K m c a = 0 := by
    rw [← hg, Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulTableRing_smul_eq_aeval_mul, Polynomial.aeval_eq_sum_range' (hN j), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [MulTableMonomial, map_mul, map_pow, smul_mul_assoc]
  have h0 := (linearIndependent_iff'.mp hli) _ _ hsum
  ext a
  rw [Polynomial.coeff_zero]
  by_cases ha : a < N
  · exact h0 (a, i) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_univ _⟩)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN i) (not_lt.mp ha))

end

section

variable {K : Type*} [Field K] {m : ℕ} {c : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Polynomial K}

attribute [local instance] TableRingPolynomialAlgebra

def TableRingOmegaBasis (hli : LinearIndependent K (MulTableMonomial K m c)) :
    Module.Basis (Fin (m + 1)) (Polynomial K) (MulTableRing K m c) :=
  Module.Basis.mk (linearIndependent_mulTableRing_omega hli) top_le_span_mulTableRing_omega

theorem tableRingOmegaBasis_apply (hli : LinearIndependent K (MulTableMonomial K m c)) (i : Fin (m + 1)) :
    TableRingOmegaBasis hli i = Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some i)) :=
  Module.Basis.mk_apply _ _ _

theorem trace_mulTableRing_omega (hli : LinearIndependent K (MulTableMonomial K m c)) (l : Fin (m + 1)) :
    Algebra.trace (Polynomial K) (MulTableRing K m c)
      (Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X (some l))) = ∑ k, c l k k := by
  rw [Algebra.trace_eq_matrix_trace (TableRingOmegaBasis hli), Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, tableRingOmegaBasis_apply, mulTableRelations_mk_mul_eq_sum_aeval]
  simp only [← mulTableRing_smul_eq_aeval_mul, ← tableRingOmegaBasis_apply hli, map_sum, map_smul,
    Module.Basis.repr_self, Finsupp.finset_sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem trace_tableRingOmegaBasis_mul (hli : LinearIndependent K (MulTableMonomial K m c)) (i j : Fin (m + 1)) :
    Algebra.trace (Polynomial K) (MulTableRing K m c)
      (TableRingOmegaBasis hli i * TableRingOmegaBasis hli j) = ∑ l, c i j l * ∑ k, c l k k := by
  rw [tableRingOmegaBasis_apply, tableRingOmegaBasis_apply, mulTableRelations_mk_mul_eq_sum_aeval]
  simp only [← mulTableRing_smul_eq_aeval_mul, map_sum, map_smul, trace_mulTableRing_omega hli, smul_eq_mul]

theorem exists_eq_tableDiscriminant_mul [IsDomain (MulTableRing K m c)] (hli : LinearIndependent K (MulTableMonomial K m c))
    (f : FractionRing (MulTableRing K m c)) (hf : IsIntegral (MulTableRing K m c) f) :
    ∃ a : MulTableRing K m c, algebraMap (MulTableRing K m c) (FractionRing (MulTableRing K m c)) a =
      algebraMap (MulTableRing K m c) (FractionRing (MulTableRing K m c))
        (Polynomial.aeval (Ideal.Quotient.mk (MulTableRelations K m c) (MvPolynomial.X none))
          (TableDiscriminant c)) * f := by
  obtain ⟨a, ha⟩ := exists_eq_det_trace_mul (TableRingOmegaBasis hli) f hf
  refine ⟨a, ?_⟩
  rw [ha]
  have hd : (Matrix.det fun i j => Algebra.trace (Polynomial K) (MulTableRing K m c)
      (TableRingOmegaBasis hli i * TableRingOmegaBasis hli j)) = TableDiscriminant c := by
    unfold TableDiscriminant
    congr 1
    funext i j
    exact trace_tableRingOmegaBasis_mul hli i j
  rw [hd]
  rfl

end

end V
end PadicSections
