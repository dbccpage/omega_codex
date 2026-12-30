import Mathlib
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.TwistedFormsAreAnchors

variable {R : Type} [Field R]

theorem prodRev_coeff (b : Multiset R) :
    ((b.map fun x => 1 - C x * X).prod).coeff (Multiset.card b) = (b.map fun x => -x).prod := by
  have h := coeff_multiset_prod_of_natDegree_le (b.map fun x => 1 - C x * X) 1 (by
    intro p hp
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hp
    compute_degree)
  rw [Multiset.card_map, mul_one] at h
  rw [h, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  simp [coeff_one]

theorem charpolyRev_coeff {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : M.charpolyRev.coeff n = M.charpoly.coeff 0 := by
  rw [← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
    revAt_le le_rfl, Nat.sub_self]

theorem expand_prodRev (b : Multiset R) :
    expand R 2 ((b.map fun x => 1 - C (x ^ 2) * X).prod) =
      (b.map fun x => 1 - C x * X).prod * ((b.map fun x => 1 - C x * X).prod).comp (-X) := by
  rw [map_multiset_prod, ← coe_compRingHom_apply, map_multiset_prod, Multiset.map_map, Multiset.map_map,
    ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp_apply, coe_compRingHom_apply, map_sub, map_one, map_mul, expand_C, expand_X, sub_comp,
    one_comp, mul_comp, C_comp, X_comp]
  rw [C_pow]
  ring

theorem expand_charpolyRev {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    expand R 2 (M ^ 2).charpolyRev = M.charpolyRev * M.charpolyRev.comp (-X) := by
  rw [← coe_compRingHom_apply]
  simp only [Matrix.charpolyRev]
  rw [← AlgHom.coe_toRingHom, RingHom.map_det, RingHom.map_det, ← Matrix.det_mul]
  congr 1
  have e1 : ((expand R 2 : R[X] →ₐ[R] R[X]) : R[X] →+* R[X]).mapMatrix (1 - (X : R[X]) • (M ^ 2).map C) =
      1 - (X ^ 2 : R[X]) • (M.map C) ^ 2 := by
    rw [← Matrix.map_pow]
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    split_ifs <;> simp
  have e2 : (compRingHom (-X : R[X])).mapMatrix (1 - (X : R[X]) • M.map C) = 1 + (X : R[X]) • M.map C := by
    refine Matrix.ext fun i j => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.add_apply]
    split_ifs <;> simp
  rw [e1, e2]
  rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, pow_two, pow_two]
  abel

theorem sqDet_gen {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (b : Multiset R) (hb : Multiset.card b = n)
    (h : (b.map fun x => 1 - C x * X).prod = M.charpolyRev) :
    b.prod = M.det ∧ ((b.map (· ^ 2)).map fun x => 1 - C x * X).prod = (M ^ 2).charpolyRev := by
  constructor
  · have h1 := prodRev_coeff b
    rw [h, hb, charpolyRev_coeff, Multiset.prod_map_neg, hb] at h1
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, h1, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  · refine expand_injective (n := 2) (by norm_num) ?_
    rw [Multiset.map_map, expand_charpolyRev, ← h]
    exact expand_prodRev b

end ArtinGaloisProofs.TwistedFormsAreAnchors
