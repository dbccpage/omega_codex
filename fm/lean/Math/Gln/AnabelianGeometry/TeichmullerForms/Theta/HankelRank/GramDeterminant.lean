import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Matrix Filter Topology
open scoped ComplexOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem norm_det_sq_le (A : Matrix ι ι ℂ) : ‖A.det‖ ^ 2 ≤ ∏ j, ∑ i, ‖A i j‖ ^ 2 := by
  have key (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ‖A.det‖ ^ 2 ≤ ∏ j, ∑ i, ‖A i j‖ ^ 2 := by
    let f (j : Fin n) : EuclideanSpace ℂ (Fin n) := .toLp 2 fun i => A i j
    let a := EuclideanSpace.basisFun (Fin n) ℂ
    let b := InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := ℂ) finrank_euclideanSpace f
    have : A.det = a.toBasis.det b * b.toBasis.det f := by
      rw [Module.Basis.det_apply, Module.Basis.det_apply, ← det_mul, ← b.coe_toBasis,
        Module.Basis.toMatrix_mul_toMatrix]
      rfl
    rw [this, norm_mul, a.det_to_matrix_orthonormalBasis, one_mul,
      InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod, ← Finset.prod_pow]
    gcongr with j
    rw [← EuclideanSpace.norm_sq_eq (f j)]
    gcongr
    simpa using norm_inner_le_norm (𝕜 := ℂ) (b j) (f j)
  let e := (Fintype.equivFin ι).symm
  rw [← det_submatrix_equiv_self e, ← e.prod_comp]
  simp only [← e.sum_comp]
  exact key _ _

theorem norm_det_mul_sq_le (W : Matrix ι κ ℂ) (U : Matrix κ ι ℂ) :
    ‖(W * U).det‖ ^ 2 ≤ (∏ a, (1 + ∑ i, ‖W i a‖ ^ 2)) * ∏ k, ∑ a, ‖U a k‖ ^ 2 := by
  simpa [det_fromBlocks_one₁₁, one_apply, apply_ite] using norm_det_sq_le (fromBlocks 1 U (-W) 0)

omit [DecidableEq ι] in
theorem star_dotProduct_self (u : ι → ℂ) : star u ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
  simp [dotProduct, Complex.conj_mul']

open scoped MatrixOrder in
theorem norm_det_le_prod_diag {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ‖A.det‖ ≤ ∏ i, (A i i).re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  convert norm_det_sq_le B using 2 with j
  · simp [star_eq_conjTranspose, sq]
  · exact congrArg Complex.re (star_dotProduct_self fun i => B i j)

theorem norm_det_smul_one_add_le {t : ℝ} (ht : 0 < t) (W : Matrix ι κ ℂ) :
    ‖((t : ℂ) • 1 + W * Wᴴ).det‖ ≤ t ^ Fintype.card ι * ∏ a, (1 + (∑ i, ‖W i a‖ ^ 2) / t) := by
  have : (t : ℂ) • 1 + W * Wᴴ = (t : ℂ) • (1 + W * (((t⁻¹ : ℝ) : ℂ) • Wᴴ)) := by
    rw [smul_add, Matrix.mul_smul, smul_smul]
    simp [ht.ne']
  rw [this, det_smul, det_one_add_mul_comm, norm_mul, norm_pow, Complex.norm_of_nonneg ht.le,
    Matrix.smul_mul]
  gcongr
  refine (norm_det_le_prod_diag (PosSemidef.one.add
    ((posSemidef_conjTranspose_mul_self W).smul (by positivity)))).trans_eq ?_
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Matrix.add_apply, Matrix.smul_apply, show (Wᴴ * W) a a = _ from star_dotProduct_self (W · a),
    smul_eq_mul, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  simp [div_eq_inv_mul]

def tensorDet {R : Type} [CommRing R] (v : (κ → ι) → κ → ι → R) : R :=
  (of fun μ k : κ → ι => ∏ n, v k n (μ n)).det

theorem map_tensorDet {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (v : (κ → ι) → κ → ι → R) : f (tensorDet v) = tensorDet fun k n l => f (v k n l) := by
  simp [tensorDet, det_apply']

theorem one_add_le_exp_rpow {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) (hq1 : q ≤ 1) :
    1 + x ≤ Real.exp (x ^ q / q) := by
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hq, ← Real.exp_mul,
    div_mul_cancel₀ _ hq.ne']
  refine (Real.rpow_add_le_add_rpow zero_le_one hx hq.le hq1).trans ?_
  rw [Real.one_rpow, add_comm]
  exact Real.add_one_le_exp _

theorem norm_tensorDet_sq_le {P : Type} [Fintype P] (W : P → κ → Matrix ι ι ℂ) {q θ b : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hW : ∀ π n, ∑ l, (∑ i, ‖W π n i l‖ ^ 2) ^ q ≤ θ)
    (π : (κ → ι) → P) (u : (κ → ι) → κ → ι → ℂ) (hu : ∀ k n, ∑ l, ‖u k n l‖ ^ 2 ≤ b) :
    ‖tensorDet fun k n => W (π k) n *ᵥ u k n‖ ^ 2 ≤
      Real.exp (Fintype.card P * θ ^ Fintype.card κ / q) *
        b ^ (Fintype.card κ * Fintype.card (κ → ι)) := by
  classical
  have hnorm (w : κ → ι → ℂ) : ∑ μ : κ → ι, ‖∏ n, w n (μ n)‖ ^ 2 = ∏ n, ∑ l, ‖w n l‖ ^ 2 := by
    simp [Fintype.prod_sum, Finset.prod_pow]
  let W' : Matrix (κ → ι) (P × (κ → ι)) ℂ := of fun μ a => ∏ n, W a.1 n (μ n) (a.2 n)
  let U' : Matrix (P × (κ → ι)) (κ → ι) ℂ :=
    of fun a k => if a.1 = π k then ∏ n, u k n (a.2 n) else 0
  have : (tensorDet fun k n => W (π k) n *ᵥ u k n) = (W' * U').det := by
    refine congrArg det (Matrix.ext fun μ k => ?_)
    simp [W', U', mul_apply, Fintype.sum_prod_type_right, mulVec, dotProduct, Fintype.prod_sum,
      Finset.prod_mul_distrib]
  rw [this]
  refine (norm_det_mul_sq_le W' U').trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · calc _ ≤ ∏ a, Real.exp ((∑ i, ‖W' i a‖ ^ 2) ^ q / q) := by
          gcongr with a
          exact one_add_le_exp_rpow (by positivity) hq hq1
      _ = Real.exp ((∑ π, ∏ n, ∑ l, (∑ i, ‖W π n i l‖ ^ 2) ^ q) / q) := by
          rw [← Real.exp_sum, ← Finset.sum_div, Fintype.sum_prod_type]
          congr 3 with π
          rw [Fintype.prod_sum]
          congr 1 with ν
          rw [Real.finsetProd_rpow _ _ fun _ _ => by positivity, ← hnorm]
          rfl
      _ ≤ Real.exp ((∑ _π : P, ∏ _n : κ, θ) / q) := by
          gcongr
          exact hW _ _
      _ = _ := by simp
  · calc _ = ∏ k, ∏ n, ∑ l, ‖u k n l‖ ^ 2 := by
          simp only [← hnorm]
          simp [U', Fintype.sum_prod_type_right, apply_ite]
      _ ≤ ∏ _k : κ → ι, ∏ _n : κ, b := by
          gcongr
          exact hu _ _
      _ = _ := by simp [pow_mul]

def InEllipsoid (B : Matrix ι ι ℂ) (v : ι → ℂ) : Prop :=
  ∀ ξ : ι → ℂ, ‖star ξ ⬝ᵥ v‖ ^ 2 ≤ (star ξ ⬝ᵥ B *ᵥ ξ).re

omit [DecidableEq ι] [DecidableEq κ] in
theorem dotProduct_mul_conjTranspose_mulVec (W : Matrix ι κ ℂ) (ξ : ι → ℂ) :
    star ξ ⬝ᵥ (W * Wᴴ) *ᵥ ξ = ((∑ a, ‖(Wᴴ *ᵥ ξ) a‖ ^ 2 : ℝ) : ℂ) := by
  rw [← star_dotProduct_self, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
    conjTranspose_conjTranspose]

omit [DecidableEq ι] in
theorem eventually_sum_rpow_lt {x : ι → ℝ} (hx : ∀ l, 0 < x l) (h : ∏ l, x l < 1) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∑ l, x l ^ q < Fintype.card ι := by
  have hd : HasDerivAt (fun q : ℝ => ∑ l, x l ^ q) (∑ l, Real.log (x l)) 0 :=
    .fun_sum fun l _ => by simpa using (Real.hasStrictDerivAt_const_rpow (hx l) 0).hasDerivAt
  have hneg : ∑ l, Real.log (x l) < 0 := by
    rw [← Real.log_prod fun l _ => (hx l).ne']
    exact Real.log_neg (Finset.prod_pos fun l _ => hx l) h
  filter_upwards [hd.tendsto_slope_zero_right.eventually_lt_const hneg, self_mem_nhdsWithin]
    with q hq (hq0 : 0 < q)
  simpa using neg_of_mul_neg_right hq (inv_pos.2 hq0).le

theorem exists_axes {B : Matrix ι ι ℂ} (hB : B.PosDef) {b : ℝ} (hb : 0 < b)
    (hdet : ‖B.det‖ < b ^ Fintype.card ι) :
    ∃ W : Matrix ι ι ℂ, (∀ᶠ q : ℝ in 𝓝[>] 0, ∑ l, (∑ i, ‖W i l‖ ^ 2) ^ q < Fintype.card ι) ∧
      ∀ v, InEllipsoid B v → ∃ u : ι → ℂ, ∑ l, ‖u l‖ ^ 2 ≤ b ∧ v = W *ᵥ u := by
  let x (l : ι) := hB.1.eigenvalues l / b
  have hx (l : ι) : 0 < x l := div_pos (hB.eigenvalues_pos l) hb
  let W : Matrix ι ι ℂ := hB.1.eigenvectorUnitary.1 * diagonal fun l => (√(x l) : ℂ)
  have hWW : B = (b : ℂ) • (W * Wᴴ) := by
    refine hB.1.spectral_theorem.trans (Matrix.ext fun i j => ?_)
    rw [Unitary.conjStarAlgAut_apply, mul_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have : (hB.1.eigenvalues l : ℂ) = b * (√(x l) * √(x l)) := by
      exact_mod_cast (by rw [Real.mul_self_sqrt (hx l).le, mul_div_cancel₀ _ hb.ne'])
    simp only [W, conjTranspose_apply, mul_diagonal]
    simp [this]
    ring
  have hcol (l : ι) : ∑ i, ‖W i l‖ ^ 2 = x l := by
    simp [W, mul_pow, ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, (hx l).le]
  have hW : IsUnit W := (isUnit_iff_isUnit_det W).2 <| Ne.isUnit fun h =>
    hB.det_pos.ne' (by rw [hWW, det_smul, det_mul, h]; simp)
  refine ⟨W, ?_, fun v hv => ?_⟩
  · simp only [hcol]
    refine eventually_sum_rpow_lt hx ?_
    rw [Finset.prod_div_distrib, div_lt_one (by positivity)]
    simpa [hB.1.det_eq_prod_eigenvalues, abs_of_pos (hB.eigenvalues_pos _)] using hdet
  · obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.2 hW v
    obtain ⟨ξ, hξ⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_conjTranspose W).2 hW) u
    refine ⟨u, ?_, rfl⟩
    have h := hv ξ
    have e : star ξ ⬝ᵥ W *ᵥ u = star (Wᴴ *ᵥ ξ) ⬝ᵥ u := by
      rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
    rw [hWW, smul_mulVec, dotProduct_smul, dotProduct_mul_conjTranspose_mulVec, e, hξ,
      star_dotProduct_self, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.norm_of_nonneg (by positivity)] at h
    nlinarith

variable {S X : Type}

def GramBound (v : S × X × X → ι → ℂ) (b : ℝ) : Prop :=
  ∀ᶠ I in atTop, ∀ z : (Fin I × Fin I → ι) → S × (Fin I → X) × (Fin I → X),
    ‖tensorDet fun k n => v ((z k).1, (z k).2.1 n.1, (z k).2.2 n.2)‖ ^ 2 ≤
      b ^ (Fintype.card (Fin I × Fin I) * Fintype.card (Fin I × Fin I → ι))

theorem gramBound_of_cells [Nonempty ι] {T : Type} [Finite T] (α β : S → X → T)
    {v : S × X × X → ι → ℂ} {b b' : ℝ} (hb : 0 < b) (hb' : b < b')
    (h : ∀ t : T × T, ∃ B : Matrix ι ι ℂ, B.PosDef ∧ ‖B.det‖ < b ^ Fintype.card ι ∧
      ∀ s x y, (α s x, β s y) = t → InEllipsoid B (v (s, x, y))) : GramBound v b' := by
  have := Fintype.ofFinite T
  choose B hB hdet hv using h
  choose W hW hu using fun t => exists_axes (hB t) hb (hdet t)
  choose u hu hvu using fun s x y => hu _ _ (hv _ s x y rfl)
  obtain ⟨q, hq, hq0, hq1⟩ := ((eventually_all.2 hW).and (Ioo_mem_nhdsGT one_pos)).exists
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨θ, hθ, hθ0, hθ1⟩ := (((eventually_all.2 fun t => lt_mem_nhds ((div_lt_one hm).2 (hq t))
    ).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT one_pos)).exists
  have hlog : 0 < Real.log (b' / b) := Real.log_pos ((one_lt_div hb).2 hb')
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul
    ((Fintype.card T : ℝ) ^ 2)
  filter_upwards [hlim.eventually_le_const (u := 1) (by simp),
    (tendsto_natCast_atTop_atTop.atTop_mul_const hlog).eventually_ge_atTop q⁻¹] with I h1 h2 z
  simp only [hvu]
  refine (norm_tensorDet_sq_le (P := (Fin I → T) × (Fin I → T))
    (fun π (n : Fin I × Fin I) => W (π.1 n.1, π.2 n.2)) hq0 hq1.le
    (fun _ _ => ((div_lt_iff₀ hm).1 (hθ _)).le)
    (fun k => (fun i => α (z k).1 ((z k).2.1 i), fun j => β (z k).1 ((z k).2.2 j))) _
    fun _ _ => hu _ _ _).trans ?_
  rw [← le_div_iff₀ (by positivity), ← div_pow, ← Real.exp_log (div_pos (hb.trans hb') hb),
    ← Real.exp_nat_mul, Real.exp_le_exp]
  calc _ = ((Fintype.card T : ℝ) ^ 2 * θ ^ I) ^ I * q⁻¹ * Fintype.card ι ^ (I * I) := by
        simp
        ring
    _ ≤ 1 ^ I * ((I * I : ℕ) * Real.log (b' / b)) * Fintype.card ι ^ (I * I) := by
        gcongr
        refine h2.trans ?_
        gcongr
        exact Nat.le_mul_self I
    _ = _ := by
        simp
        ring

end MainClauses.AnabelianReciprocity.Forms.Theta
