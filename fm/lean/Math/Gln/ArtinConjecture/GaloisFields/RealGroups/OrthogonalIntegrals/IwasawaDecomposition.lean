import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.Steps
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.a5_l2a
variable {N : ℕ}

abbrev M (N : ℕ) := Matrix (Fin N) (Fin N) ℝ
abbrev V (N : ℕ) := Fin N × Fin N → ℝ
abbrev P (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2}

def toM (x : V N) : M N := Matrix.of fun i j => x (i, j)
def toT (p : P N → ℝ) : M N := Matrix.of fun i j => if h : i ≤ j then p ⟨(i, j), h⟩ else 0

theorem toTriangular_blockTriangular (p : P N → ℝ) : (toT p).BlockTriangular id := fun i j h => dif_neg (not_le.2 h)

@[fun_prop]
theorem continuous_toMatrix₂ : Continuous (toM : V N → M N) := continuous_matrix fun i j => continuous_apply (i, j)

@[fun_prop]
theorem continuous_toTriangular : Continuous (toT : (P N → ℝ) → M N) := continuous_matrix fun i j => by
  by_cases h : i ≤ j <;> simp [toT, h] <;> fun_prop

theorem toMatrix_entries (X : M N) : toM (fun p => X p.1 p.2) = X := rfl

theorem det_tri {ι α : Type} [Fintype ι] [DecidableEq ι] [LinearOrder α] (A : Matrix ι ι ℝ) (β : ι → α)
    (hβ : Function.Injective β) (h : A.BlockTriangular β) : A.det = ∏ i, A i i := by
  letI : LinearOrder ι := LinearOrder.lift' β hβ
  have h' : A.IsUpperTriangular := fun i j hij => h hij
  convert Matrix.det_of_isUpperTriangular h'

theorem lint_mat {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.det ≠ 0)
    (g : (ι → ℝ) → ENNReal) (hg : Measurable g) :
    ∫⁻ x, g (A *ᵥ x) = ENNReal.ofReal |A.det|⁻¹ * ∫⁻ x, g x := by
  have hm : Measurable (Matrix.toLin' A) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have h := lintegral_map (μ := (volume : Measure (ι → ℝ))) hg hm
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hA, lintegral_smul_measure, abs_inv, smul_eq_mul] at h
  simpa [Matrix.toLin'_apply] using h.symm

open Kronecker in
theorem lint_mulR (s : M N) (hs : s.det ≠ 0) (G : M N → ENNReal) (hG : Measurable fun x => G (toM x)) :
    ∫⁻ x, G (toM x * s) = ENNReal.ofReal ((|s.det| ^ N)⁻¹) * ∫⁻ x, G (toM x) := by
  have e : ∀ x : V N, toM x * s = toM (((1 : M N) ⊗ₖ sᵀ) *ᵥ x) := by
    intro x; ext i j
    simp [toM, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  have d : ((1 : M N) ⊗ₖ sᵀ).det = s.det ^ N := by simp [Matrix.det_kronecker]
  simp only [e]
  rw [lint_mat _ (by rw [d]; exact pow_ne_zero _ hs) (fun x => G (toM x)) hG, d, abs_pow]

open Kronecker in
theorem lint_mulL (s : M N) (hs : s.det ≠ 0) (G : M N → ENNReal) (hG : Measurable fun x => G (toM x)) :
    ∫⁻ x, G (s * toM x) = ENNReal.ofReal ((|s.det| ^ N)⁻¹) * ∫⁻ x, G (toM x) := by
  have e : ∀ x : V N, s * toM x = toM ((s ⊗ₖ (1 : M N)) *ᵥ x) := by
    intro x; ext i j
    simp [toM, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
  have d : (s ⊗ₖ (1 : M N)).det = s.det ^ N := by simp [Matrix.det_kronecker]
  simp only [e]
  rw [lint_mat _ (by rw [d]; exact pow_ne_zero _ hs) (fun x => G (toM x)) hG, d, abs_pow]

theorem sum_triangularIndex_eq (F : Fin N × Fin N → ℝ) (p : P N → ℝ) :
    ∑ q : P N, F q.1 * p q = ∑ i, ∑ k, F (i, k) * toT p i k := by
  rw [← Fintype.sum_prod_type (fun x : Fin N × Fin N => F x * toT p x.1 x.2),
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x : Fin N × Fin N => x.1 ≤ x.2))
      (fun x _ h => by simp at h; simp [toT, not_le.2 h])]
  rw [Finset.sum_subtype (Finset.univ.filter fun x : Fin N × Fin N => x.1 ≤ x.2) (p := fun x => x.1 ≤ x.2)
    (by simp)]
  exact Finset.sum_congr rfl fun q _ => by simp [toT, q.2]

theorem diag_mul {a b : M N} (ha : a.BlockTriangular id) (hb : b.BlockTriangular id) (j : Fin N) :
    (a * b) j j = a j j * b j j := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)
  rcases lt_or_gt_of_ne hk with h | h
  · rw [ha h, zero_mul]
  · rw [hb h, mul_zero]

def mR (b : M N) : Matrix (P N) (P N) ℝ := Matrix.of fun q q' => if q.1.1 = q'.1.1 then b q'.1.2 q.1.2 else 0
def mL (b : M N) : Matrix (P N) (P N) ℝ := Matrix.of fun q q' => if q.1.2 = q'.1.2 then b q.1.1 q'.1.1 else 0

theorem toTriangular_rightMulMatrix (b : M N) (hb : b.BlockTriangular id) (p : P N → ℝ) : toT (mR b *ᵥ p) = toT p * b := by
  ext i j
  by_cases h : i ≤ j
  · have := sum_triangularIndex_eq (fun x : Fin N × Fin N => if i = x.1 then b x.2 j else 0) p
    rw [show toT (mR b *ᵥ p) i j = (mR b *ᵥ p) ⟨(i, j), h⟩ from dif_pos h]
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, mR]
    rw [this]
    simp [Matrix.mul_apply, mul_comm, Finset.sum_ite_irrel]
  · rw [toTriangular_blockTriangular _ (not_le.1 h), (toTriangular_blockTriangular p).mul hb (not_le.1 h)]

theorem toTriangular_leftMulMatrix (b : M N) (hb : b.BlockTriangular id) (p : P N → ℝ) : toT (mL b *ᵥ p) = b * toT p := by
  ext i j
  by_cases h : i ≤ j
  · have := sum_triangularIndex_eq (fun x : Fin N × Fin N => if j = x.2 then b i x.1 else 0) p
    rw [show toT (mL b *ᵥ p) i j = (mL b *ᵥ p) ⟨(i, j), h⟩ from dif_pos h]
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, mL]
    rw [this]
    simp [Matrix.mul_apply, ite_mul]
  · rw [toTriangular_blockTriangular _ (not_le.1 h), hb.mul (toTriangular_blockTriangular p) (not_le.1 h)]

theorem det_rightMulMatrix (b : M N) (hb : b.BlockTriangular id) :
    (mR b).det = ∏ j, b j j ^ (j.val + 1) := by
  rw [det_tri _ (fun q : P N => toLex (q.1.1, OrderDual.toDual q.1.2)) (fun q q' h => by
    simpa [Subtype.ext_iff, Prod.ext_iff] using h)]
  · simp only [mR, Matrix.of_apply, if_true]
    rw [← Finset.prod_subtype (Finset.univ.filter fun x : Fin N × Fin N => x.1 ≤ x.2) (p := fun x => x.1 ≤ x.2)
      (by simp) (fun x => b x.2 x.2), Finset.prod_filter, Fintype.prod_prod_type, Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only
    rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_ge_eq_Iic, Fin.card_Iic]
  · intro q q' h
    simp only [mR, Matrix.of_apply]
    split_ifs with e
    · refine hb ?_
      simpa [Prod.Lex.toLex_lt_toLex, e] using h
    · rfl

theorem det_leftMulMatrix (b : M N) (hb : b.BlockTriangular id) :
    (mL b).det = ∏ i, b i i ^ (N - i.val) := by
  rw [det_tri _ (fun q : P N => toLex (q.1.2, q.1.1)) (fun q q' h => by
    simp [Subtype.ext_iff, Prod.ext_iff] at h ⊢; tauto)]
  · simp only [mL, Matrix.of_apply, if_true]
    rw [← Finset.prod_subtype (Finset.univ.filter fun x : Fin N × Fin N => x.1 ≤ x.2) (p := fun x => x.1 ≤ x.2)
      (by simp) (fun x => b x.1 x.1), Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only
    rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_le_eq_Ici, Fin.card_Ici]
  · intro q q' h
    simp only [mL, Matrix.of_apply]
    split_ifs with e
    · refine hb ?_
      simpa [Prod.Lex.toLex_lt_toLex, e] using h
    · rfl

theorem iwasawa_exists_triangular_mul_orthogonal (X : M N) (hX : X.det ≠ 0) : ∃ b k : M N, b.BlockTriangular id ∧ b.det ≠ 0 ∧
    k ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧ X = b * k := by
  let f : Fin N → EuclideanSpace ℝ (Fin N) := fun j => WithLp.toLp 2 fun i => X⁻¹ i j
  have hc : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = Fintype.card (Fin N) := by simp
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis hc f
  let R : M N := e.toBasis.toMatrix f
  let Q : M N := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.toMatrix e
  have hR : R.BlockTriangular id := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_isUpperTriangular hc f
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin N) ℝ :=
    OrthonormalBasis.toMatrix_orthonormalBasis_mem_orthogonal _ _
  have hQR : Q * R = X⁻¹ := by
    have := Module.Basis.toMatrix_mul_toMatrix (EuclideanSpace.basisFun (Fin N) ℝ).toBasis e.toBasis f
    simp only [OrthonormalBasis.coe_toBasis] at this
    rw [this]; ext i j; simp [f, Module.Basis.toMatrix_apply]
  have hd : Q.det * R.det ≠ 0 := by
    rw [← Matrix.det_mul, hQR]; simpa [Matrix.det_nonsing_inv] using hX
  have hRd : R.det ≠ 0 := (mul_ne_zero_iff.1 hd).2
  haveI := Matrix.invertibleOfIsUnitDet R (isUnit_iff_ne_zero.2 hRd)
  refine ⟨R⁻¹, Qᵀ, Matrix.blockTriangular_inv_of_blockTriangular hR,
    by simpa [Matrix.det_nonsing_inv] using hRd, ?_, ?_⟩
  · have h := Unitary.star_mem hQ
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · rw [← Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff _ _).1 hQ), ← Matrix.mul_inv_rev, hQR,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hX)]

end ArtinGaloisProofs.a5_l2a
