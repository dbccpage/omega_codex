import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.LieAlgebraStatements
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.TraceForm

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing

theorem exists_vector_killed_by_commutators_of_trace_form_zero {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (L : LieSubalgebra K (Module.End K V))
    (h : ∀ x ∈ L, ∀ y ∈ L, LinearMap.trace K V (x * y) = 0) :
    ∃ v : V, v ≠ 0 ∧ ∀ x ∈ L, ∀ y ∈ L, (x * y - y * x) v = 0 := by
  have hφ : ∀ x : L, LieModule.toEnd K L V x = (x : Module.End K V) := by
    intro x; ext v; rfl
  have h0 : LieModule.traceForm K L V = 0 := by
    ext x y
    rw [LieModule.traceForm_apply_apply, hφ, hφ]
    exact h x x.2 y y.2
  have := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero (R := K) (L := L) (M := V) h0
  have := LieModule.nontrivial_max_triv_of_isNilpotent K (LieAlgebra.derivedSeries K L 1) V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule K (LieAlgebra.derivedSeries K L 1) V)
  refine ⟨v, fun h' => hv0 (by ext; simpa using h'), fun x hx y hy => ?_⟩
  have hmem : ⁅(⟨x, hx⟩ : L), (⟨y, hy⟩ : L)⁆ ∈ LieAlgebra.derivedSeries K L 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  have h1 := (LieModule.mem_maxTrivSubmodule K _ V v).mp hv ⟨_, hmem⟩
  first
    | exact h1
    | simpa [LieIdeal.coe_bracket_of_module, LieSubalgebra.coe_bracket_of_module, Ring.lie_def] using h1

section
variable {K m : Type} [Field K] [Fintype m] [DecidableEq m]

def adjointKroneckerMatrix (X : Matrix m m K) : Matrix (m × m) (m × m) K := X ⊗ₖ (1 : Matrix m m K) - (1 : Matrix m m K) ⊗ₖ Xᵀ
def conjugationSpan (S : Set (Matrix m m K)) : Submodule K (Matrix (m × m) (m × m) K) :=
  Submodule.span K ((fun a => a ⊗ₖ a.adjugateᵀ) '' S)

theorem mem_conjugationLieAlgebra_iff_adjoint_mem (S : Set (Matrix m m K)) (X : Matrix m m K) : X ∈ conjugationLieAlgebra S ↔ adjointKroneckerMatrix X ∈ conjugationSpan S := by
  unfold conjugationLieAlgebra adjointKroneckerMatrix conjugationSpan
  rw [Submodule.mem_comap]
  rfl

theorem adjointKroneckerMatrix_lie (X Y : Matrix m m K) : adjointKroneckerMatrix (X * Y - Y * X) = adjointKroneckerMatrix X * adjointKroneckerMatrix Y - adjointKroneckerMatrix Y * adjointKroneckerMatrix X := by
  have hs1 : ∀ A B : Matrix m m K, (A - B) ⊗ₖ (1 : Matrix m m K) = A ⊗ₖ 1 - B ⊗ₖ 1 := fun A B => by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [sub_mul]
  have hs2 : ∀ A B : Matrix m m K, (1 : Matrix m m K) ⊗ₖ (A - B) = 1 ⊗ₖ A - 1 ⊗ₖ B := fun A B => by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [mul_sub]
  simp only [adjointKroneckerMatrix, sub_mul, mul_sub, ← Matrix.mul_kronecker_mul, one_mul, mul_one, Matrix.transpose_sub,
    Matrix.transpose_mul, hs1, hs2]
  abel
