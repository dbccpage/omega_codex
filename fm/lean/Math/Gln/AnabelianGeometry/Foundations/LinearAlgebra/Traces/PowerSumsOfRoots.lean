import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.TracePowerRoots

noncomputable section

namespace PadicSections
namespace G
namespace TracePowRoots

theorem trace_pow_roots {K : Type} [Field K] [IsAlgClosed K] [Infinite K] {m : Type} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (j : ℕ) (hj : 1 ≤ j) :
    (A ^ j).trace = (A.charpoly.roots.map (· ^ j)).sum := by
  let e := Fintype.equivFin m
  have h1 := CharpolyPowerTrace.trace_pow_eq (Matrix.reindex e e A) j hj
  rw [Matrix.charpoly_reindex] at h1
  rw [← h1, ← Matrix.reindexAlgEquiv_apply K K e, ← map_pow, Matrix.reindexAlgEquiv_apply]
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag]
  exact (Equiv.sum_comp e.symm (fun i => (A ^ j) i i)).symm

theorem sum_getD {R : Type} [CommRing R] (j : ℕ) (hj : 1 ≤ j) :
    ∀ (L : List R) (N : ℕ), L.length ≤ N → ∑ k : Fin N, (L.getD k 0) ^ j = (L.map (· ^ j)).sum
  | [], N, _ => by simp [zero_pow (by omega : j ≠ 0)]
  | a :: L, 0, h => by simp at h
  | a :: L, N + 1, h => by
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [sum_getD j hj L N (by simp at h; omega)]

end TracePowRoots
end G
end PadicSections
