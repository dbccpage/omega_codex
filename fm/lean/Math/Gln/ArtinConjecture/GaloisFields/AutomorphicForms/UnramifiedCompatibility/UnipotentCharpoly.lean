import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.UnipotentCharpolySatake
open Polynomial Matrix

theorem det_one_sub_nil {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : IsNilpotent M) : (1 - M).det = 1 := by
  have h1 : M.charpoly = X ^ Fintype.card (Fin n) :=
    sub_eq_zero.mp (IsNilpotent.eq_zero (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h))
  have h2 := Matrix.eval_charpoly M 1
  rw [h1] at h2
  simpa [map_one] using h2.symm

theorem det_sub_nil {n : ℕ} {B N : Matrix (Fin n) (Fin n) ℂ} (hB : IsUnit B.det) (hc : Commute B N)
    (hN : IsNilpotent N) : (B - N).det = B.det := by
  have e : B - N = B * (1 - B⁻¹ * N) := by
    rw [mul_sub, mul_one, ← mul_assoc, Matrix.mul_nonsing_inv B hB, one_mul]
  have hc' : Commute B⁻¹ N := by
    show B⁻¹ * N = N * B⁻¹
    calc B⁻¹ * N = B⁻¹ * (N * B) * B⁻¹ := by
            rw [mul_assoc, mul_assoc, Matrix.mul_nonsing_inv B hB, mul_one]
      _ = B⁻¹ * (B * N) * B⁻¹ := by rw [hc.eq]
      _ = N * B⁻¹ := by rw [← mul_assoc, Matrix.nonsing_inv_mul B hB, one_mul]
  rw [e, Matrix.det_mul, det_one_sub_nil (by rw [hc'.eq]; exact hc'.symm.isNilpotent_mul_right hN), mul_one]

theorem charpoly_mul_unip {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ) (hc : Commute A U)
    (hu : IsNilpotent (U - 1)) : (A * U).charpoly = A.charpoly := by
  have hA1 : Commute A (U - 1) := hc.sub_right (Commute.one_right A)
  have hNn : IsNilpotent (A * (U - 1)) := by rw [hA1.eq]; exact hA1.symm.isNilpotent_mul_right hu
  have hAN : Commute A (A * (U - 1)) := (Commute.refl A).mul_right hA1
  have hAU : A * U = A + A * (U - 1) := by rw [mul_sub, mul_one]; abel
  apply Polynomial.eq_of_infinite_eval_eq
  have hne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hfin : {t : ℂ | A.charpoly.eval t = 0}.Finite :=
    (A.charpoly.roots.toFinset.finite_toSet).subset fun t ht => by
      simpa [Polynomial.mem_roots hne] using ht
  refine (Set.infinite_univ.sdiff hfin).mono fun t ht => ?_
  have h0 : A.charpoly.eval t ≠ 0 := ht.2
  show (A * U).charpoly.eval t = A.charpoly.eval t
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly] at *
  rw [hAU, sub_add_eq_sub_sub]
  exact det_sub_nil (isUnit_iff_ne_zero.2 h0)
    ((Matrix.scalar_commute t (fun r => Commute.all _ _) _).sub_left hAN) hNn

theorem charpoly_eq_prod {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (M.charpoly.roots.map fun z => X - C z).prod = M.charpoly :=
  Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic M)
    IsAlgClosed.card_roots_eq_natDegree

theorem charpoly_of_conj {n : ℕ} {B C : Matrix (Fin n) (Fin n) ℂ} (Y : GL (Fin n) ℂ)
    (h : B * Y.val = Y.val * C) : B.charpoly = C.charpoly := by
  have e : B = Y.val * C * Y⁻¹.val := by
    rw [← h, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

end ArtinGaloisProofs.UnipotentCharpolySatake
