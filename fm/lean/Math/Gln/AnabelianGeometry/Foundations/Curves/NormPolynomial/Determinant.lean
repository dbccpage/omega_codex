import Mathlib

noncomputable section

namespace PadicSections
namespace G

open MvPolynomial

def AffinePencilDet {R : Type} [CommRing R] {n s : ℕ} (M : Fin (s + 1) → Matrix (Fin n) (Fin n) R) :
    MvPolynomial (Fin s) R :=
  Matrix.det (Matrix.of fun i j => C (M 0 i j) + ∑ r : Fin s, X r * C (M r.succ i j))

theorem eval_map_affinePencilDet {R T : Type} [CommRing R] [CommRing T] {n s : ℕ} (φ : R →+* T)
    (M : Fin (s + 1) → Matrix (Fin n) (Fin n) R) (x : Fin s → T) :
    eval x ((AffinePencilDet M).map φ) =
      Matrix.det (Matrix.of fun i j => φ (M 0 i j) + ∑ r : Fin s, x r * φ (M r.succ i j)) := by
  have h : eval x ((AffinePencilDet M).map φ) = eval₂Hom φ x (AffinePencilDet M) := by
    rw [eval_map]; rfl
  rw [h, AffinePencilDet, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply]

theorem norm_affine_eq_det_leftMulMatrix {K L : Type} [Field K] [Field L] [Algebra K L] {n s : ℕ}
    (b : Module.Basis (Fin n) K L) (y : Fin (s + 1) → L) (x : Fin s → K) :
    Algebra.norm K (y 0 + ∑ r : Fin s, algebraMap K L (x r) * y r.succ) =
      Matrix.det (Matrix.of fun i j => Algebra.leftMulMatrix b (y 0) i j +
        ∑ r : Fin s, x r * Algebra.leftMulMatrix b (y r.succ) i j) := by
  rw [Algebra.norm_eq_matrix_det b]
  congr 1
  ext i j
  simp only [map_add, map_sum, map_mul, AlgHom.commutes, Matrix.of_apply, Matrix.add_apply,
    Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
    smul_eq_mul]

end G
end PadicSections
