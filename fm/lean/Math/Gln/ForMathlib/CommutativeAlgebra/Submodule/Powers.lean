import Gln.ForMathlib.CommutativeAlgebra.Generators
import Gln.ForMathlib.LinearAlgebra.Subspace.Chain

open Set

theorem pow_mul_le_pow_mul_of_mul_le_mul {M : Type*} [CommMonoid M] [Preorder M] [MulLeftMono M]
    {a b c : M} (h : a * c ≤ b * c) (n : ℕ) : a ^ n * c ≤ b ^ n * c := by
  induction n with
  | zero => simp
  | succ n ih => grw [pow_succ, mul_assoc, h, mul_left_comm, ih, pow_succ', mul_assoc]

namespace Submodule

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

theorem span_singleton_mul_le_iff_le_comap {B : Type*} [Semiring B] [Algebra R B] {a : B}
    {N V : Submodule R B} : (R ∙ a) * N ≤ V ↔ N ≤ V.comap (LinearMap.mulLeft R a) := by
  rw [← map_le_iff_le_comap, span_singleton_mul]
  rfl

theorem finrank_span_singleton_mul [IsDomain A] {a : A} (ha : a ≠ 0) (P : Submodule R A) :
    Module.finrank R ((R ∙ a) * P : Submodule R A) = Module.finrank R P := by
  rw [span_singleton_mul]
  exact (P.equivMapOfInjective (LinearMap.mulLeft R a) (mul_right_injective₀ ha)).finrank_eq.symm

theorem span_range_pow {ι : Type*} (x : ι → A) (n : ℕ) :
    span R (range x) ^ n = span R (range fun ν : Fin n → ι ↦ ∏ i, x (ν i)) := by
  rw [span_pow]
  congr 1
  ext a
  simp only [Set.mem_pow, List.prod_ofFn]
  exact Set.rangeFactorization_surjective.comp_left.exists

theorem mem_span_range_pow_iff {ι : Type*} {x : ι → A} {n : ℕ} {y : A} :
    y ∈ span R (range x) ^ n ↔
      ∃ F : MvPolynomial ι R, F.IsHomogeneous n ∧ MvPolynomial.aeval x F = y := by
  have image : (MvPolynomial.homogeneousSubmodule ι R n).map (MvPolynomial.aeval x).toLinearMap =
      span R (range x) ^ n := by
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X, map_span, ← Set.range_comp]
    simp [Function.comp_def]
  simp [← image]

theorem span_pow_le_span_range_pow_mul {ι : Type*} [Fintype ι] (x : ι → A) {p N : ℕ}
    (hN : Fintype.card ι * (p - 1) < N) :
    span R (range x) ^ N ≤ span R (range fun i ↦ x i ^ p) * span R (range x) ^ (N - p) := by
  classical
  rw [span_range_pow x N, span_le, range_subset_iff]
  intro ν
  obtain ⟨i, many⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card ν (n := p - 1) (by simpa)
  obtain ⟨t, subset, rfl⟩ := Finset.exists_subset_card_eq (Nat.le_of_pred_lt many)
  have equal : ∏ j ∈ t, x (ν j) = x i ^ t.card := Finset.prod_eq_pow_card (by grind)
  have rest : ∏ j ∈ tᶜ, x (ν j) ∈ span R (range x) ^ (N - t.card) := by
    simpa [Finset.card_compl] using SetLike.prod_mem_graded (fun n : ℕ ↦ span R (range x) ^ n)
      (fun _ ↦ 1) (x ∘ ν) (F := tᶜ) (by simp [mem_span_of_mem])
  rw [← t.prod_mul_prod_compl, equal]
  exact mul_mem_mul (subset_span ⟨i, rfl⟩) rest

end Submodule
