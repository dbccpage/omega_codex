import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Statements

namespace PadicSections
namespace G
namespace CharpolyReciprocalMatrix

open Polynomial Matrix

variable {R : Type} [CommRing R] {n : ℕ}

theorem charpoly_smul (u : Rˣ) (A : Matrix (Fin n) (Fin n) R) :
    ((u : R) • A).charpoly = C ((u : R) ^ n) * A.charpoly.comp (C ((u⁻¹ : Rˣ) : R) * X) := by
  have h1 : A.charpoly.comp (C ((u⁻¹ : Rˣ) : R) * X) =
      det ((compRingHom (C ((u⁻¹ : Rˣ) : R) * X)).mapMatrix (charmatrix A)) := by
    rw [← RingHom.map_det]; rfl
  have h2 : (C ((u : R)) : R[X]) • (compRingHom (C ((u⁻¹ : Rˣ) : R) * X)).mapMatrix (charmatrix A) =
      charmatrix ((u : R) • A) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    change C (u : R) * (charmatrix A i j).comp (C ((u⁻¹ : Rˣ) : R) * X) = _
    by_cases hij : i = j
    · subst hij
      rw [charmatrix_apply_eq, charmatrix_apply_eq, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc,
        ← C_mul, Units.mul_inv, C_1, one_mul, Matrix.smul_apply, smul_eq_mul, C_mul]
    · rw [charmatrix_apply_ne _ _ _ hij, charmatrix_apply_ne _ _ _ hij, neg_comp, C_comp, mul_neg,
        Matrix.smul_apply, smul_eq_mul, C_mul]
  rw [h1, charpoly, ← h2, det_smul, Fintype.card_fin, C_pow]

theorem charpolyOfReciprocalMatrix_holds : CharpolyOfReciprocalMatrix := by
  unfold CharpolyOfReciprocalMatrix
  intro R _ n M N q P _ hq hNM hP hrec
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  obtain ⟨u, rfl⟩ := hq
  have hdet : IsUnit N.det := by
    have h := congrArg Matrix.det hNM
    rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin] at h
    exact isUnit_of_mul_isUnit_left (h ▸ u.isUnit.pow n)
  have hNu : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).2 hdet
  have hM : M = (u : R) • N⁻¹ := by
    calc M = N⁻¹ * (N * M) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul N hdet, Matrix.one_mul]
      _ = _ := by rw [hNM, Matrix.mul_smul, Matrix.mul_one]
  have hinv := Matrix.charpoly_inv N hNu
  rw [← Matrix.reverse_charpoly, hP] at hinv
  have hP0 : IsUnit (P.coeff 0) := by
    have h := Matrix.det_eq_sign_charpoly_coeff N
    rw [hP] at h; rw [h] at hdet; exact isUnit_of_mul_isUnit_right hdet
  obtain ⟨v, hv⟩ := hP0
  have hrev : P.reverse = C ((v⁻¹ : Rˣ) : R) * P.comp (C (u : R) * X) := by
    rw [hrec, ← hv, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul]
  have hcc : (C (u : R) * X).comp (C ((u⁻¹ : Rˣ) : R) * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul]
  have hform : M.charpoly = C ((u : R) ^ n * ((-1) ^ n * (Ring.inverse N.det * ((v⁻¹ : Rˣ) : R)))) * P := by
    rw [hM, charpoly_smul, hinv, hrev, Fintype.card_fin]
    simp only [mul_comp, C_comp, pow_comp, neg_comp, one_comp, comp_assoc, hcc, comp_X]
    simp only [C_mul, C_pow, C_neg, C_1]
    ring
  have h1 : M.charpoly.coeff n = 1 := by
    have h := (Matrix.charpoly_monic M).coeff_natDegree
    rwa [charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  have h2 : P.coeff n = 1 := by
    have h := (Matrix.charpoly_monic N).coeff_natDegree
    rwa [charpoly_natDegree_eq_dim, Fintype.card_fin, hP] at h
  rw [hform, coeff_C_mul, h2, mul_one] at h1
  rw [hform, h1, C_1, one_mul]

end CharpolyReciprocalMatrix
end G
end PadicSections
