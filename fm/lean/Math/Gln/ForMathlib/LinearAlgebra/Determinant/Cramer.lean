import Gln.ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis
import Gln.ForMathlib.LinearAlgebra.Rank.Factorisation

open Module Function

theorem Submodule.exists_apply_ne_zero_of_mem_span {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {s : Set M} {x : M} (hx : x ∈ span R s)
    (f : M →ₗ[R] N) (ne_zero : f x ≠ 0) : ∃ y ∈ s, f y ≠ 0 := by
  contrapose! ne_zero
  exact (span_le (p := f.ker)).2 ne_zero hx

namespace Matrix

variable {m n r : Type*}

variable {R : Type*} [CommRing R]

section Minors

variable [Fintype r] [DecidableEq r]

def maximalMinor (A : Matrix r n R) (I : r → n) : R := (A.submatrix id I).det

theorem adjugate_submatrix_mul_apply_eq_maximalMinor (A : Matrix r n R) (I : r → n) (j : r)
    (c : n) : ((A.submatrix id I).adjugate * A) j c = A.maximalMinor (update I j c) := by
  have columns : A.submatrix id (update I j c) = (A.submatrix id I).updateCol j (A · c) := by
    ext i k
    by_cases h : k = j <;> simp [h]
  rw [maximalMinor, columns, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

end Minors

variable [DecidableEq n] (A : Matrix m n R) (p : n → m ⊕ n)

def completion : Matrix n n R := (A.fromRows 1).submatrix p id

theorem completion_apply_mem {T : Set R} (zero_mem : 0 ∈ T) (one_mem : 1 ∈ T)
    (mem : ∀ i j, A i j ∈ T) (i j : n) :
    A.completion p i j ∈ T := by
  cases eq : p i <;> simp [completion, eq, mem, Matrix.one_apply, ite_mem, zero_mem, one_mem]

variable [Fintype n]

theorem completion_map {S : Type*} [CommRing S] (φ : R →+* S) :
    (A.map φ).completion p = φ.mapMatrix (A.completion p) := by
  simp [completion, ← submatrix_map, fromRows_map]

theorem fromRows_mul_adjugate_apply (i : m ⊕ n) (j : n) :
    (A.fromRows 1 * (A.completion p).adjugate) i j = (A.completion (update p j i)).det := by
  simpa [completion, maximalMinor, ← transpose_submatrix, ← adjugate_transpose,
    ← transpose_mul, -fromRows_mul]
    using (A.fromRows 1)ᵀ.adjugate_submatrix_mul_apply_eq_maximalMinor p j i

theorem det_completion_smul {x : n → R} (solves : A *ᵥ x = 0) : (A.completion p).det • x =
    ∑ j with (p j).isRight, (A.completion p *ᵥ x) j • (A.completion p).adjugate.col j := by
  set G := A.completion p
  have unit (j) (ne : (G *ᵥ x) j ≠ 0) : (p j).isRight := by
    rcases eq : p j with i | i
    · exact absurd (by simpa [G, completion, mulVec, eq] using congrFun solves i) ne
    · rfl
  calc G.det • x = G.adjugate *ᵥ G *ᵥ x := by simp [adjugate_mul, smul_mulVec]
    _ = ∑ j, (G *ᵥ x) j • G.adjugate.col j := by
      simpa only [op_smul_eq_smul] using! G.adjugate.mulVec_eq_sum _
    _ = _ := (Finset.sum_filter_of_ne fun j _ ne ↦ unit j (left_ne_zero_of_smul ne)).symm

theorem exists_mulVec_adjugate_eq_zero [Nontrivial R] : ∃ p, (A.completion p).det ≠ 0 ∧
    ∀ j, (p j).isRight → A *ᵥ (A.completion p).adjugate.col j = 0 := by
  obtain ⟨p, det_ne, fewest⟩ :=
    exists_minimalFor_of_wellFoundedLT (fun p ↦ (A.completion p).det ≠ 0)
    (fun p ↦ {j | (p j).isRight}) ⟨.inr, det_one.trans_ne one_ne_zero⟩
  refine ⟨p, det_ne, fun j unit ↦ funext fun i ↦ by_contra fun ne ↦ ?_⟩
  let q := update p j (.inl i)
  have replaced : (A.completion q).det ≠ 0 := (fromRows_mul_adjugate_apply ..).symm.trans_ne ne
  have fewer (l) (hl : (q l).isRight) : (p l).isRight := by grind
  simpa [q] using fewest replaced fewer unit

end Matrix
