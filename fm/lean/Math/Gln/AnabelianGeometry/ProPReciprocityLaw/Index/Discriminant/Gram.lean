import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Discriminant
open Matrix Submodule Set
open LinearMap (BilinForm)

variable {ι κ σ E : Type} [AddCommGroup E] [Module ℝ E] {B T : BilinForm ℝ E}

structure IsEuclidean (B : BilinForm ℝ E) : Prop where
  symm : ∀ x y, B x y = B y x
  pos : ∀ x ≠ 0, 0 < B x x

theorem IsEuclidean.nonneg (hB : IsEuclidean B) (x : E) : 0 ≤ B x x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact (hB.pos x h).le

theorem IsEuclidean.eq_zero (hB : IsEuclidean B) {x : E} (h : B x x = 0) : x = 0 :=
  not_not.1 fun hx => (hB.pos x hx).ne' h

theorem IsEuclidean.exists_projection [FiniteDimensional ℝ E] (hB : IsEuclidean B)
    (U : Submodule ℝ E) : ∃ π : E →ₗ[ℝ] E, (∀ x, x - π x ∈ U) ∧ (∀ x, ∀ y ∈ U, B y (π x) = 0) ∧
      ∀ x, B (π x) (π x) ≤ B x x := by
  have hc : IsCompl U (B.orthogonal U) :=
    (BilinForm.isCompl_orthogonal_iff_disjoint fun x y h => (hB.symm y x).trans h).2
      (disjoint_def.2 fun x hx h => hB.eq_zero (h x hx))
  obtain ⟨π, h₁, h₂⟩ : ∃ π : E →ₗ[ℝ] E, (∀ x, x - π x ∈ U) ∧ ∀ x, ∀ y ∈ U, B y (π x) = 0 :=
    ⟨projection _ _ hc.symm, sub_projection_mem hc.symm, projection_apply_mem hc.symm⟩
  refine ⟨π, h₁, h₂, fun x => ?_⟩
  have h₃ := h₂ x _ (h₁ x)
  have h₄ := hB.nonneg (x - π x)
  simp only [map_sub, LinearMap.sub_apply] at h₃ h₄
  linarith [hB.symm x (π x)]

def gramMatrix (B : BilinForm ℝ E) (v : ι → E) : Matrix ι ι ℝ := of fun i j => B (v i) (v j)

@[simp] theorem gramMatrix_apply (B : BilinForm ℝ E) (v : ι → E) (i j : ι) :
    gramMatrix B v i j = B (v i) (v j) := rfl

theorem isHermitian_gramMatrix (h : ∀ x y, T x y = T y x) (v : ι → E) :
    (gramMatrix T v).IsHermitian := by
  ext i j
  exact h _ _

variable [Fintype ι] [Fintype κ] [Fintype σ]

theorem apply_sum_smul (B : BilinForm ℝ E) (v : ι → E) (x y : ι → ℝ) :
    B (∑ i, x i • v i) (∑ i, y i • v i) = x ⬝ᵥ gramMatrix B v *ᵥ y := by
  rw [BilinForm.sum_left]
  simp [dotProduct, mulVec, Finset.mul_sum, mul_comm, mul_left_comm]

theorem IsEuclidean.posDef (hB : IsEuclidean B) {v : ι → E} (hv : LinearIndependent ℝ v) :
    (gramMatrix B v).PosDef :=
  .of_dotProduct_mulVec_pos (isHermitian_gramMatrix hB.symm v) fun x hx => by
    rw [star_trivial, ← apply_sum_smul]
    exact hB.pos _ fun h => hx (funext (Fintype.linearIndependent_iff.1 hv x h))

theorem IsEuclidean.exists_bound [FiniteDimensional ℝ E] (hB : IsEuclidean B) (T : BilinForm ℝ E) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x, |(c • T) x x| ≤ B x x := by
  let core : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => hB.symm y x
      re_inner_nonneg := hB.nonneg
      add_left := by simp
      smul_left := by simp
      definite := fun x => hB.eq_zero }
  let _ : NormedAddCommGroup E := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ E := .ofCore _
  let T' := T.toContinuousBilinearMap
  refine ⟨(‖T'‖ + 1)⁻¹, by positivity, inv_le_one_of_one_le₀ (by linarith [norm_nonneg T']),
    fun x => ?_⟩
  have h₁ : |T x x| ≤ ‖T'‖ * ‖x‖ * ‖x‖ := T'.le_opNorm₂ x x
  have h₂ : B x x = ‖x‖ * ‖x‖ := real_inner_self_eq_norm_mul_norm x
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity), h₂]
  linarith [mul_self_nonneg ‖x‖]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq σ]

open scoped MatrixOrder in
theorem exists_orthonormal {G : Matrix ι ι ℝ} (hG : G.PosDef) :
    ∃ S : Matrix ι ι ℝ, Sᵀ * G * S = 1 := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hG.posSemidef.nonneg
  have hR : R * R⁻¹ = 1 :=
    mul_nonsing_inv R (right_ne_zero_of_mul (det_mul (star R) R ▸ hG.det_pos.ne')).isUnit
  refine ⟨R⁻¹, ?_⟩
  change R⁻¹ᵀ * (Rᵀ * R) * R⁻¹ = 1
  rw [← mul_assoc, ← transpose_mul, hR, transpose_one, one_mul, hR]

theorem abs_det_le_det {A G : Matrix ι ι ℝ} (hA : A.IsHermitian) (hG : G.PosDef)
    (h : ∀ x, |x ⬝ᵥ A *ᵥ x| ≤ x ⬝ᵥ G *ᵥ x) : |A.det| ≤ G.det := by
  obtain ⟨S, hS⟩ := exists_orthonormal hG
  have hA' : (Sᵀ * A * S).IsHermitian := isHermitian_conjTranspose_mul_mul S hA
  have conj (M : Matrix ι ι ℝ) (x : ι → ℝ) :
      (S *ᵥ x) ⬝ᵥ M *ᵥ S *ᵥ x = x ⬝ᵥ (Sᵀ * M * S) *ᵥ x := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  have h₁ : |(Sᵀ * A * S).det| ≤ 1 := by
    rw [hA'.det_eq_prod_eigenvalues, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    have hx : ⇑(hA'.eigenvectorBasis i) ⬝ᵥ ⇑(hA'.eigenvectorBasis i) = 1 :=
      hA'.eigenvectorBasis.inner_eq_one i
    have := h (S *ᵥ ⇑(hA'.eigenvectorBasis i))
    rwa [conj, conj, hS, hA'.mulVec_eigenvectorBasis, one_mulVec, dotProduct_smul, hx,
      smul_eq_mul, mul_one] at this
  have h₂ : A.det = (Sᵀ * A * S).det * G.det := by
    have := congrArg det hS
    simp only [det_mul, det_one] at this ⊢
    linear_combination -A.det * this
  rw [h₂, abs_mul, abs_of_pos hG.det_pos]
  exact mul_le_of_le_one_left hG.det_pos.le h₁

def gramDet (B : BilinForm ℝ E) (v : ι → E) : ℝ := (gramMatrix B v).det

theorem IsEuclidean.gramDet_pos (hB : IsEuclidean B) {v : ι → E} (hv : LinearIndependent ℝ v) :
    0 < gramDet B v := (hB.posDef hv).det_pos

theorem linearIndependent_of_gramDet_ne_zero {v : ι → E} (h : gramDet B v ≠ 0) :
    LinearIndependent ℝ v :=
  .of_comp (LinearMap.pi fun j => B.flip (v j)) (linearIndependent_rows_of_det_ne_zero h)

theorem gramDet_comp_equiv (B : BilinForm ℝ E) (v : ι → E) (e : κ ≃ ι) :
    gramDet B (v ∘ e) = gramDet B v := det_submatrix_equiv_self e (gramMatrix B v)

theorem gramDet_smul (c : ℝ) (B : BilinForm ℝ E) (v : ι → E) :
    gramDet (c • B) v = c ^ Fintype.card ι * gramDet B v := det_smul (gramMatrix B v) c

theorem gramDet_sum_smul (B : BilinForm ℝ E) (v : ι → E) (P : Matrix ι ι ℝ) :
    gramDet B (fun i => ∑ j, P i j • v j) = P.det ^ 2 * gramDet B v := by
  have : gramMatrix B (fun i => ∑ j, P i j • v j) = P * (gramMatrix B v * Pᵀ) := by
    ext i j
    exact apply_sum_smul B v _ _
  rw [gramDet, this, det_mul, det_mul, det_transpose, gramDet]
  ring

theorem gramDet_sumElim {π : E → E} {k : κ → E} (h₁ : ∀ x, x - π x ∈ span ℝ (range k))
    (h₂ : ∀ x, ∀ y ∈ span ℝ (range k), B y (π x) = 0) (a : ι → E) :
    gramDet B (Sum.elim a k) = gramDet B (π ∘ a) * gramDet B k := by
  choose c hc using fun i => (mem_span_range_iff_exists_fun ℝ).1 (h₁ (a i))
  have e₁ : Sum.elim a k = fun i => ∑ j,
      (fromBlocks 1 (of c) 0 1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) i j • Sum.elim (π ∘ a) k j := by
    ext (i | i) <;> simp [Matrix.one_apply, hc]
  have e₂ : gramMatrix B (Sum.elim (π ∘ a) k) =
      fromBlocks (gramMatrix B (π ∘ a)) (of fun i j => B (π (a i)) (k j)) 0 (gramMatrix B k) := by
    ext (i | i) (j | j) <;> simp [h₂ _ _ (subset_span (mem_range_self _))]
  rw [e₁, gramDet_sum_smul]
  simp [gramDet, e₂]

theorem IsEuclidean.abs_gramDet_le (hB : IsEuclidean B) (hT : ∀ x y, T x y = T y x)
    (h : ∀ x, |T x x| ≤ B x x) {v : ι → E} (hv : LinearIndependent ℝ v) :
    |gramDet T v| ≤ gramDet B v :=
  abs_det_le_det (isHermitian_gramMatrix hT v) (hB.posDef hv) fun x => by
    rw [← apply_sum_smul, ← apply_sum_smul]
    exact h _

variable [FiniteDimensional ℝ E]

theorem IsEuclidean.abs_gramDet_mul_le (hB : IsEuclidean B) (hT : ∀ x y, T x y = T y x)
    (h : ∀ x, |T x x| ≤ B x x) {a : ι → E} {k : κ → E} (hv : LinearIndependent ℝ (Sum.elim a k))
    (hk : ∀ x ∈ span ℝ (range k), ∀ y ∈ span ℝ (range a) ⊔ span ℝ (range k), T y x = 0) :
    |gramDet T a| * gramDet B k ≤ gramDet B (Sum.elim a k) := by
  obtain ⟨π, h₁, h₂, -⟩ := hB.exists_projection (span ℝ (range k))
  have hpos := hB.gramDet_pos hv
  rw [gramDet_sumElim h₁ h₂] at hpos ⊢
  have : gramDet T a = gramDet T (π ∘ a) := by
    refine congrArg det (Matrix.ext fun i j => ?_)
    have e₁ := hk _ (h₁ (a j)) _ (mem_sup_left (subset_span (mem_range_self i)))
    have e₂ := hk _ (h₁ (a i)) _ (mem_sup_left (subset_span (mem_range_self j)))
    have e₃ := hk _ (h₁ (a j)) _ (mem_sup_right (h₁ (a i)))
    rw [hT] at e₂
    simp only [map_sub, LinearMap.sub_apply, gramMatrix_apply, Function.comp] at e₁ e₂ e₃ ⊢
    linarith
  rw [this]
  exact mul_le_mul_of_nonneg_right
    (hB.abs_gramDet_le hT h (linearIndependent_of_gramDet_ne_zero (left_ne_zero_of_mul hpos.ne')))
    (hB.gramDet_pos (hv.comp _ Sum.inr_injective)).le

theorem IsEuclidean.gramDet_mul_le (hB : IsEuclidean B) {a : ι → E} {k : κ → E} {w : σ → E}
    (hv : LinearIndependent ℝ (Sum.elim a k)) (hw : LinearIndependent ℝ w)
    (hk : span ℝ (range k) ≤ span ℝ (range w)) :
    gramDet B (Sum.elim a w) * gramDet B k ≤ gramDet B (Sum.elim a k) * gramDet B w := by
  obtain ⟨π, h₁, h₂, h₃⟩ := hB.exists_projection (span ℝ (range w))
  have := hB.abs_gramDet_mul_le (T := B.comp π π) (fun _ _ => hB.symm _ _)
    (fun x => (abs_of_nonneg (hB.nonneg (π x))).trans_le (h₃ x)) hv fun x hx y _ =>
      (hB.symm _ _).trans (h₂ y (π x) (by simpa using sub_mem (hk hx) (h₁ x)))
  rw [gramDet_sumElim h₁ h₂, mul_right_comm]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ this) (hB.gramDet_pos hw).le
  exact mul_le_mul_of_nonneg_right (le_abs_self _)
    (hB.gramDet_pos (hv.comp _ Sum.inr_injective)).le

theorem IsEuclidean.gramDet_insert (hB : IsEuclidean B) {v : ι → E} (hv : LinearIndependent ℝ v)
    {e : E} (he : e ∉ span ℝ (range v)) :
    gramDet B (Sum.elim (fun _ : Unit => e) v) ∈ Ioc 0 (B e e * gramDet B v) := by
  obtain ⟨π, h₁, h₂, h₃⟩ := hB.exists_projection (span ℝ (range v))
  rw [gramDet_sumElim h₁ h₂, show gramDet B (π ∘ fun _ : Unit => e) = B (π e) (π e) from
    det_unique _]
  exact ⟨mul_pos (hB.pos _ fun h => he (by simpa [h] using h₁ e)) (hB.gramDet_pos hv),
    mul_le_mul_of_nonneg_right (h₃ e) (hB.gramDet_pos hv).le⟩

end MainClauses.AnabelianReciprocity.ProP.Index.Discriminant
