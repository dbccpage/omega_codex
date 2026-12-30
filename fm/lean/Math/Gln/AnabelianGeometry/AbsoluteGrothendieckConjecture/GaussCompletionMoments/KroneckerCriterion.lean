import Mathlib

noncomputable section

open scoped Matrix

theorem kron_fin {H : Type*} [Field H] (F : Subfield H) {N : ℕ} (w : Fin N → H)
    (hw : Function.Injective w) (M : Fin N → H) (hM : ∀ y, M y ≠ 0)
    (hs : ∀ n : ℕ, ∑ y, M y * w y ^ n ∈ F) (i : ℕ) :
    (∏ y, (Polynomial.X - Polynomial.C (w y))).coeff i ∈ F := by
  classical
  set P := ∏ y, (Polynomial.X - Polynomial.C (w y)) with hPdef
  set s : ℕ → H := fun n => ∑ y, M y * w y ^ n with hsdef
  have hPm : P.Monic := Polynomial.monic_prod_of_monic _ _ (fun y _ => Polynomial.monic_X_sub_C _)
  have hPd : P.natDegree = N := by
    rw [hPdef, Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
    simp
  have hcN : P.coeff N = 1 := by
    rw [← hPd]
    exact hPm.coeff_natDegree
  have hroot : ∀ y, P.eval (w y) = 0 := by
    intro y
    rw [hPdef, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp)
  have hrec : ∀ k : ℕ, ∑ j ∈ Finset.range (N + 1), P.coeff j * s (k + j) = 0 := by
    intro k
    have e1 : ∑ y, M y * w y ^ k * P.eval (w y) =
        ∑ j ∈ Finset.range (N + 1), P.coeff j * s (k + j) := by
      simp only [Polynomial.eval_eq_sum_range, hPd, Finset.mul_sum, hsdef]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [← e1]
    simp [hroot]
  let A : Matrix (Fin N) (Fin N) H := Matrix.of fun k j => s (k + j)
  let c : Fin N → H := fun j => P.coeff j
  let b : Fin N → H := fun k => s (k + N)
  have hAc : A *ᵥ c = -b := by
    funext k
    have h := hrec k
    rw [Finset.sum_range_succ, hcN, one_mul,
      ← Fin.sum_univ_eq_sum_range (fun j => P.coeff j * s (k + j))] at h
    simp only [Matrix.mulVec, dotProduct, A, c, b, Matrix.of_apply, Pi.neg_apply]
    rw [eq_neg_iff_add_eq_zero, ← h]
    congr 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hAV : A = (Matrix.vandermonde w)ᵀ * Matrix.diagonal M * Matrix.vandermonde w := by
    ext k j
    rw [Matrix.mul_apply]
    simp only [A, Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.vandermonde_apply, hsdef]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hdet : A.det ≠ 0 := by
    rw [hAV, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have hV := Matrix.det_vandermonde_ne_zero_iff.mpr hw
    exact mul_ne_zero (mul_ne_zero hV (Finset.prod_ne_zero_iff.mpr fun y _ => hM y)) hV
  let AF : Matrix (Fin N) (Fin N) F := Matrix.of fun k j => ⟨s (k + j), hs _⟩
  let bF : Fin N → F := fun k => ⟨s (k + N), hs _⟩
  have hAmap : AF.map F.subtype = A := by
    ext k j
    rfl
  have hdetF : IsUnit AF.det := by
    rw [isUnit_iff_ne_zero]
    intro h
    apply hdet
    rw [← hAmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  let xF : Fin N → F := AF⁻¹ *ᵥ (-bF)
  have hx : AF *ᵥ xF = -bF := by
    simp only [xF, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetF, Matrix.one_mulVec]
  have hxH : A *ᵥ (F.subtype ∘ xF) = -b := by
    funext k
    rw [← hAmap, ← RingHom.map_mulVec, hx]
    rfl
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hcx : c = F.subtype ∘ xF :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit (hAc.trans hxH.symm)
  rcases lt_trichotomy i N with hi | hi | hi
  · have := congrFun hcx ⟨i, hi⟩
    simp only [c] at this
    rw [this]
    exact SetLike.coe_mem _
  · rw [hi, hcN]
    exact F.one_mem
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hPd ▸ hi)]
    exact F.zero_mem

theorem kronecker_coeff_prod_X_sub_C_mem_of_power_sums_mem {H : Type*} [Field H] (F : Subfield H) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (v : Y → H) (hv : Function.Injective v) (M : Y → H) (hM : ∀ y, M y ≠ 0)
    (hs : ∀ n : ℕ, ∑ y, M y * v y ^ n ∈ F) (i : ℕ) :
    (∏ y, (Polynomial.X - Polynomial.C (v y))).coeff i ∈ F := by
  let e := Fintype.equivFin Y
  have h := kron_fin F (v ∘ e.symm) (hv.comp e.symm.injective) (M ∘ e.symm)
    (fun y => hM _) (fun n => by
      have := hs n
      rwa [← e.symm.sum_comp] at this) i
  rwa [← e.symm.prod_comp]

end
