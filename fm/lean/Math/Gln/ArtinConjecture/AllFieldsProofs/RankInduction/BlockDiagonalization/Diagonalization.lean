import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.SelmerBlockMultiplicativity
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Gal.Det Matrix Polynomial
variable {n : ℕ} {k : Type} [Field k]

def dgHom (i : Fin (n + 1)) : Ot (0 : Fin n → k) →ₐ[k] k :=
  .ofLinearMap ⟨⟨fun a => (Ot.of (0 : Fin n → k)).symm a i i, fun a b => by simp⟩, fun c a => by simp⟩
    (by simp) (fun a b => by simp [Ot.symm_mul, triangularAlgebraMul_zero_apply_diag])

theorem dgHom_of (i : Fin (n + 1)) (y : Mat n k) : dgHom i (Ot.of 0 y) = y i i := by simp [dgHom]

theorem charpoly_prod (y : Mat n k) : (toMat 0 y).charpoly = ∏ i, (X - Polynomial.C (y i i)) := by
  rw [Matrix.charpoly_of_upperTriangular]
  · simp only [toMat_apply, wt_self, one_mul]
  · intro i l (x : l < i)
    rw [toMat_apply, show wt (0 : Fin n → k) i l = 0 from Finset.prod_eq_zero (Finset.mem_univ ⟨l, by omega⟩) (if_pos ⟨le_rfl, x⟩), zero_mul]

theorem isUnit_of_diag {a : MatrixVectorAlgebra n k} (h : ∀ i, a.y i i ≠ 0) : IsUnit a := by
  let P := (toMat 0 a.y).charpoly
  obtain ⟨c, hc⟩ : X ∣ P - Polynomial.C (P.coeff 0) := X_dvd_iff.2 (by simp)
  have hne : P.coeff 0 ≠ 0 := by
    simp only [P, charpoly_prod, coeff_zero_prod, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
    exact Finset.prod_ne_zero_iff.2 fun i _ => neg_ne_zero.2 (h i)
  let b : MatrixVectorAlgebra n k := -(P.coeff 0)⁻¹ • aeval a c
  have key : a * aeval a c = aeval a P - algebraMap k _ (P.coeff 0) := by
    rw [← aeval_C, ← map_sub, hc, map_mul, aeval_X]
  have hy : (a * b - 1).y = 0 := by
    apply (Ot.of (0 : Fin n → k)).injective
    rw [← MatrixVectorAlgebra.toOt_eq_of, map_zero]
    simp only [b, mul_smul_comm, key, map_sub, map_one, map_smul, ← aeval_algHom_apply, AlgHom.commutes]
    rw [show aeval (MatrixVectorAlgebra.toTriangularAlgebra a) P = 0 from Ot.aeval_charpoly 0 a.y, zero_sub, smul_neg, neg_smul, neg_neg,
      Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hne, one_smul, sub_self]
  have hz : (a * b - 1) * (a * b - 1) = 0 := by ext <;> simp [hy]
  have hab : IsUnit (a * b) := by
    have : IsNilpotent (a * b - 1) := ⟨2, by rw [pow_two, hz]⟩
    simpa using this.isUnit_one_add
  have hcomm : Commute a b := (show Commute a (aeval a c) from by simpa only [aeval_X] using (Commute.all X c).map (aeval a)).smul_right _
  exact (hcomm.isUnit_mul_iff.1 hab).1

theorem exists_diag (a : MatrixVectorAlgebra n k) (h : Function.Injective fun i => a.y i i) :
    ∃ j : (MatrixVectorAlgebra n k)ˣ, ((↑j⁻¹ : MatrixVectorAlgebra n k) * a * ↑j).y = Matrix.diagonal fun i => a.y i i := by
  let d := fun i => a.y i i
  let A : Ot (0 : Fin n → k) := Ot.of 0 a.y
  let q := fun i => ∏ l ∈ Finset.univ.erase i, (X - Polynomial.C (d l))
  let E := fun i => Ot.of (0 : Fin n → k) (Matrix.single i i 1)
  let J := ∑ i, aeval A (q i) * E i
  have kill : ∀ i, A * aeval A (q i) = d i • aeval A (q i) := fun i => by
    have : aeval A ((X - Polynomial.C (d i)) * q i) = 0 := by
      rw [Finset.mul_prod_erase _ (fun l => X - Polynomial.C (d l)) (Finset.mem_univ i), ← charpoly_prod]
      exact Ot.aeval_charpoly 0 a.y
    simpa [sub_mul, sub_eq_zero, Algebra.smul_def] using this
  have hE : ∀ i, E i * Ot.of 0 (Matrix.diagonal d) = d i • E i := fun i => by
    rw [← Ot.of_algebraMul, ← map_smul]
    congr 1
    ext x y
    rw [orderMul_apply, Finset.sum_eq_single y (fun m _ hm => by simp [hm]) (by simp)]
    simp only [cst_right, one_mul, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs with hxy
    · rw [← hxy.2, mul_comm]
    · simp
  have hJ : A * J = J * Ot.of 0 (Matrix.diagonal d) := by
    simp only [J, Finset.mul_sum, Finset.sum_mul, mul_assoc, hE, ← mul_assoc A, kill, mul_smul_comm, smul_mul_assoc]
  have hd : ∀ i, dgHom i J = (q i).eval (d i) := fun i => by
    have hA : dgHom i A = d i := dgHom_of i _
    simp only [J, map_sum, map_mul, ← aeval_algHom_apply, hA, E, dgHom_of, Matrix.single_apply]
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
    simp
  let Y := (Ot.of (0 : Fin n → k)).symm J
  have hu : IsUnit (MatrixVectorAlgebra.mk Y 0) := isUnit_of_diag fun i => by
    show dgHom i J ≠ 0
    rw [hd, eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun l hl => by simpa [sub_eq_zero] using h.ne (Finset.ne_of_mem_erase hl).symm
  refine ⟨hu.unit, (Ot.of (0 : Fin n → k)).injective ?_⟩
  have eJ : MatrixVectorAlgebra.toTriangularAlgebra (hu.unit : MatrixVectorAlgebra n k) = J := by simp [MatrixVectorAlgebra.toOt_eq_of, Y]
  rw [← MatrixVectorAlgebra.toOt_eq_of, map_mul, map_mul, eJ, mul_assoc, show MatrixVectorAlgebra.toTriangularAlgebra a = A from rfl, hJ, ← mul_assoc, ← eJ, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem diag_poly {a b : MatrixVectorAlgebra n k} {e : Fin (n + 1) → k} {j : (MatrixVectorAlgebra n k)ˣ} (ha : ((↑j⁻¹ : MatrixVectorAlgebra n k) * a * ↑j).y = Matrix.diagonal e)
    (η : Fin (n + 1) → k) (hb : b.y = 1 + orderPolyShift 0 η a.y) {i l : Fin (n + 1)} (h : i ≠ l) : ((↑j⁻¹ : MatrixVectorAlgebra n k) * b * ↑j).y i l = 0 := by
  let S : Subalgebra k (Ot (0 : Fin n → k)) :=
    { carrier := {x | ∀ i l, i ≠ l → (Ot.of (0 : Fin n → k)).symm x i l = 0}
      mul_mem' := fun {x y} hx hy i l il => by
        rw [Ot.symm_mul, orderMul_apply]
        exact Finset.sum_eq_zero fun m _ => by
          rcases eq_or_ne i m with rfl | im
          · simp [hy i l il]
          · simp [hx i m im]
      add_mem' := fun {x y} hx hy i l il => by simp [hx i l il, hy i l il]
      algebraMap_mem' := fun r i l il => by
        rw [Algebra.algebraMap_eq_smul_one]
        simp [il] }
  let cj : MatrixVectorAlgebra n k →+* MatrixVectorAlgebra n k :=
    { toFun := fun x => ↑j⁻¹ * x * ↑j
      map_one' := by simp
      map_mul' := fun x y => by simp [mul_assoc]
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add, add_mul] }
  have he : MatrixVectorAlgebra.toTriangularAlgebra (cj (1 + MatrixVectorAlgebra.poly η a)) = MatrixVectorAlgebra.toTriangularAlgebra (cj b) := by
    simp only [cj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, map_mul]
    congr 2
    simp only [MatrixVectorAlgebra.toOt_eq_of, MatrixVectorAlgebra.add_y, MatrixVectorAlgebra.one_y, MatrixVectorAlgebra.poly_y, hb]
  have hm : MatrixVectorAlgebra.toTriangularAlgebra (cj a) ∈ S := fun i l il => by
    simp only [MatrixVectorAlgebra.toOt_eq_of, LinearEquiv.symm_apply_apply, cj, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ha, Matrix.diagonal_apply_ne _ il]
  have hs : ∀ (c : k) (x : MatrixVectorAlgebra n k), cj (c • x) = c • cj x := fun c x => by simp [cj, mul_smul_comm, smul_mul_assoc]
  have : MatrixVectorAlgebra.toTriangularAlgebra (cj b) ∈ S := by
    rw [← he]
    simp only [MatrixVectorAlgebra.poly, map_add, map_one, map_sum, hs, map_smul, map_pow, map_sub]
    exact add_mem (one_mem _) (sum_mem fun m _ => S.smul_mem (pow_mem (sub_mem hm (one_mem _)) _) _)
  have h2 := this i l h
  simp only [MatrixVectorAlgebra.toOt_eq_of, LinearEquiv.symm_apply_apply] at h2
  exact h2

end ArtinAllFieldsProofs.SelmerBlockMultiplicativity
