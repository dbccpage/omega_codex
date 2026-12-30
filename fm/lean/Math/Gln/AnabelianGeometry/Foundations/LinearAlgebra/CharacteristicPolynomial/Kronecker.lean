import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.CharacteristicPolynomial.HomogeneousDeterminant

namespace PadicSections
namespace G
namespace VirtualEigenvalueFunctions₂

open Polynomial Matrix

theorem det_scalar_sub_X_smul_eq_prod_roots {F m : Type} [Field F] [IsAlgClosed F] [Fintype m] [DecidableEq m]
    (A : Matrix m m F) (x : F) :
    (Matrix.scalar m (C x) - (X : F[X]) • A.map C).det =
      (A.charpoly.roots.map fun a => C x - C a * X).prod := by
  apply Polynomial.funext
  intro y
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, Polynomial.coe_evalRingHom,
    eval_multiset_prod, Multiset.map_map]
  have h : (evalRingHom y).mapMatrix (Matrix.scalar m (C x) - (X : F[X]) • A.map C) =
      Matrix.scalar m x - y • A := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij]; ring
  rw [h, det_scalar_sub_smul_eq_prod_roots]
  simp

theorem charpoly_kronecker_eq_prod_roots {F m n : Type} [Field F] [IsAlgClosed F] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m F) (B : Matrix n n F) :
    (Matrix.kroneckerMap (· * ·) A B).charpoly =
      ((A.charpoly.roots.bind fun a => B.charpoly.roots.map (a * ·)).map fun c => X - C c).prod := by
  apply Polynomial.funext
  intro x
  let f : F[X] →+* Matrix n n F := (aeval B).toRingHom
  let Mx : Matrix m m F[X] := Matrix.scalar m (C x) - (X : F[X]) • A.map C
  have hcomp : (Mx.map f).comp m m n n F = Matrix.scalar (m × n) x - Matrix.kroneckerMap (· * ·) A B := by
    ext ⟨i, k⟩ ⟨j, l⟩
    change f (Mx i j) k l = _
    by_cases hij : i = j
    · subst hij
      by_cases hkl : k = l
      · subst hkl; simp [Mx, f, Matrix.algebraMap_eq_diagonal]
      · simp [Mx, f, Matrix.algebraMap_eq_diagonal, hkl]
    · simp [Mx, f, Matrix.algebraMap_eq_diagonal, hij]
  let g : F[X] →* F := Matrix.detMonoidHom.comp (f : F[X] →* Matrix n n F)
  have hg : ∀ p, (f p).det = g p := fun p => rfl
  rw [eval_charpoly, ← hcomp, ← Matrix.det_det, det_scalar_sub_X_smul_eq_prod_roots, hg, map_multiset_prod, Multiset.map_map,
    eval_multiset_prod,
    Multiset.map_map, Multiset.map_bind, Multiset.prod_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  have h2 : f (C x - C a * X) = Matrix.scalar n x - a • B := by
    simp [f, Algebra.smul_def, Matrix.algebraMap_eq_diagonal]
  simp only [Function.comp_apply, ← hg, h2, det_scalar_sub_smul_eq_prod_roots, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  simp [mul_comm]

end VirtualEigenvalueFunctions₂
end G
end PadicSections
