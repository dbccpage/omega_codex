import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.UnitRootZeta.SemilinearCharpolyFixed

namespace PadicSections
namespace G
namespace CharpolyRootsOfBlocks

open Polynomial

variable {K : Type} [Field K] [IsAlgClosed K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem charpoly_lin (A : Matrix ι ι K) : LinearMap.charpoly (Matrix.toLin' A) = A.charpoly := by
  rw [← LinearMap.charpoly_toMatrix (Matrix.toLin' A) (Pi.basisFun K ι), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

theorem roots_pow (A : Matrix ι ι K) (j : ℕ) (hj : 1 ≤ j) :
    (A ^ j).charpoly.roots = A.charpoly.roots.map (· ^ j) := by
  have h := charpoly_pow_eq_prod_roots (Matrix.toLin' A) j hj
  have hp : ∀ k : ℕ, Matrix.toLin' (A ^ k) = (Matrix.toLin' A) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
    | succ k ih => rw [pow_succ, pow_succ, Matrix.toLin'_mul, ih]; rfl
  rw [← hp, charpoly_lin, charpoly_lin] at h
  rw [h, show (fun a => X - C (a ^ j)) = (fun a => X - C a) ∘ (· ^ j) from rfl, ← Multiset.map_map,
    roots_multiset_prod_X_sub_C]

theorem psum_eq (A : Matrix ι ι K) (k : ℕ) (hk : 1 ≤ k) :
    (A.charpoly.roots.map (· ^ k)).sum = (A ^ k).trace := by
  rw [Matrix.trace_eq_sum_roots_charpoly, roots_pow A k hk]

theorem prod_roots (A : Matrix ι ι K) : A.charpoly = (A.charpoly.roots.map fun a => X - C a).prod :=
  (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic A)

omit [IsAlgClosed K] in
theorem charmatrix_bd {o m : Type} [Fintype o] [DecidableEq o] [Fintype m] [DecidableEq m]
    (B : o → Matrix m m K) :
    Matrix.charmatrix (Matrix.blockDiagonal B) = Matrix.blockDiagonal fun k => Matrix.charmatrix (B k) := by
  ext ⟨i, k⟩ ⟨j, k'⟩
  simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hk : k = k'
  · subst hk; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · simp [hk]

omit [IsAlgClosed K] in
theorem charpoly_bd {o m : Type} [Fintype o] [DecidableEq o] [Fintype m] [DecidableEq m]
    (B : o → Matrix m m K) : (Matrix.blockDiagonal B).charpoly = ∏ k, (B k).charpoly := by
  rw [Matrix.charpoly, charmatrix_bd, Matrix.det_blockDiagonal]; rfl

omit [IsAlgClosed K] in
theorem roots_blocks {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (V : Matrix (n × m) (n × m) K) (B : n → Matrix m m K)
    (hV : ∀ i s j t, V (i, s) (j, t) = if i = j then B i s t else 0) :
    V.charpoly.roots = ∑ i, (B i).charpoly.roots := by
  have hV' : V = Matrix.reindex (Equiv.prodComm m n) (Equiv.prodComm m n) (Matrix.blockDiagonal B) := by
    ext ⟨i, s⟩ ⟨j, t⟩
    simp [Matrix.reindex_apply, Matrix.blockDiagonal_apply, hV]
  have hc : V.charpoly = ∏ k, (B k).charpoly := by
    rw [hV', Matrix.charpoly_reindex, charpoly_bd]
  rw [hc, roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun k _ => (Matrix.charpoly_monic (B k)).ne_zero)]
  rfl

end CharpolyRootsOfBlocks
end G
end PadicSections
