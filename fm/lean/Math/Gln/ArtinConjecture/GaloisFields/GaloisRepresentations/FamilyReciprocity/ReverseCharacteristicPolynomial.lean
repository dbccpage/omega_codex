import Mathlib
set_option autoImplicit false
open Polynomial Matrix
noncomputable section
namespace ArtinGaloisProofs.ReciprocityGaloisIdentification

variable {n m R S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [CommRing R] [CommRing S]

theorem charpolyRev_map (f : R →+* S) (P : Matrix n n R) : (P.map f).charpolyRev = P.charpolyRev.map f := by
  unfold Matrix.charpolyRev
  rw [← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

theorem charpolyRev_submatrix (e : m ≃ n) (P : Matrix n n R) : (P.submatrix e e).charpolyRev = P.charpolyRev := by
  unfold Matrix.charpolyRev
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, e.injective.eq_iff]

theorem charpolyRev_diag (u v : n → R) (huv : ∀ i, u i * v i = 1) (P : Matrix n n R) :
    (diagonal u * P * diagonal v).charpolyRev = P.charpolyRev := by
  unfold Matrix.charpolyRev
  have hA : diagonal (fun i => C (u i)) * diagonal (fun i => C (v i)) = (1 : Matrix n n R[X]) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; rw [← C_mul, huv, C_1]
  have e : (1 : Matrix n n R[X]) - (X : R[X]) • (diagonal u * P * diagonal v).map C =
      diagonal (fun i => C (u i)) * (1 - (X : R[X]) • P.map C) * diagonal (fun i => C (v i)) := by
    have hm : (diagonal u * P * diagonal v).map C =
        diagonal (fun i => C (u i)) * P.map C * diagonal (fun i => C (v i)) := by
      rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), diagonal_map (map_zero _)]
    rw [hm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hA, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, det_mul, det_mul, mul_right_comm, ← det_mul, hA, det_one, one_mul]

end ArtinGaloisProofs.ReciprocityGaloisIdentification
