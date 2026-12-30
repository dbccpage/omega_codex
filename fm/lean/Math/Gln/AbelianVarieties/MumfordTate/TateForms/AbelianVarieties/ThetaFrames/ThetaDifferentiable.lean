import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g g' n j : ℕ} {Z : Mat ℂ g} {O O' : Mat ℂ (g + g)} {k : Mat ℝ (g + g)}

lemma finSumFinEquiv_symm_addNat₂ (i : Fin g) :
    finSumFinEquiv.symm (Fin.addNat i g) = (Sum.inr i : Fin g ⊕ Fin g) := by
  rw [← Fin.natAdd_eq_addNat]; exact finSumFinEquiv_symm_apply_natAdd i

lemma dotProduct_symplecticMatrix_mulVec₂ {R : Type} [CommRing R] (x y : Fin (g + g) → R) :
    x ⬝ᵥ (StandardAlternatingMatrix₂ R g *ᵥ y) = fs x ⬝ᵥ sn y - sn x ⬝ᵥ fs y := by
  simp [StandardAlternatingMatrix₂, dotProduct, mulVec, Fin.sum_univ_add, fs, sn, Matrix.one_apply, Finset.mul_sum,
    Finset.sum_sub_distrib, sub_eq_add_neg, finSumFinEquiv_symm_addNat₂]

lemma append_addNat_apply {α : Type} (u v : Fin g → α) (i : Fin g) :
    Fin.append u v (Fin.addNat i g) = v i := by
  rw [← Fin.natAdd_eq_addNat]; exact Fin.append_right u v i

lemma firstHalf_mulVec (O : Mat ℂ (g + g)) (u : Fin (g + g) → ℂ) : fs (O *ᵥ u) = top O *ᵥ u := rfl
lemma secondHalf_mulVec (O : Mat ℂ (g + g)) (u : Fin (g + g) → ℂ) : sn (O *ᵥ u) = bot O *ᵥ u := rfl
lemma firstHalf_append₂ {α : Type} (u v : Fin g → α) : fs (Fin.append u v) = u := by
  funext i; simp [fs]
lemma secondHalf_append₂ {α : Type} (u v : Fin g → α) : sn (Fin.append u v) = v := by
  funext i; exact Fin.append_right u v i
lemma firstHalf_realCast (x : Fin (g + g) → ℝ) : fs (rc x) = rc (fs x) := rfl
lemma secondHalf_ofReal (x : Fin (g + g) → ℝ) : sn (rc x) = rc (sn x) := rfl
lemma firstHalf_sub (u v : Fin (g + g) → ℂ) : fs (u - v) = fs u - fs v := rfl
lemma firstHalf_add₂ (u v : Fin (g + g) → ℝ) : fs (u + v) = fs u + fs v := rfl
lemma secondHalf_add₂ (u v : Fin (g + g) → ℝ) : sn (u + v) = sn u + sn v := rfl
lemma realCast_vector_add (x y : Fin n → ℝ) : rc (x + y) = rc x + rc y := by funext i; simp [rc]

lemma symplectic_form_eq_top_bot_blocks (O : Mat ℂ (g + g)) (u w : Fin (g + g) → ℂ) :
    u ⬝ᵥ (Oᵀ * StandardAlternatingMatrix₂ ℂ g * O) *ᵥ w
      = (top O *ᵥ u) ⬝ᵥ (bot O *ᵥ w) - (bot O *ᵥ u) ⬝ᵥ (top O *ᵥ w) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct_symplecticMatrix_mulVec₂]
  simp only [firstHalf_mulVec, secondHalf_mulVec]

lemma top_bot_blocks_of_legendre_relation (h : Leg O) (u w : Fin (g + g) → ℂ) :
    (top O *ᵥ u) ⬝ᵥ (bot O *ᵥ w) - (bot O *ᵥ u) ⬝ᵥ (top O *ᵥ w)
      = (2 * Real.pi * I : ℂ) * (fs u ⬝ᵥ sn w - sn u ⬝ᵥ fs w) := by
  rw [← symplectic_form_eq_top_bot_blocks, h, smul_mulVec, dotProduct_smul, dotProduct_symplecticMatrix_mulVec₂, smul_eq_mul]

lemma legendre_relation_of_top_bot_blocks (hO : ∀ u w : Fin (g + g) → ℂ,
    (top O *ᵥ u) ⬝ᵥ (bot O *ᵥ w) - (bot O *ᵥ u) ⬝ᵥ (top O *ᵥ w)
      = (2 * Real.pi * I : ℂ) * (fs u ⬝ᵥ sn w - sn u ⬝ᵥ fs w)) : Leg O := by
  have key : ∀ (M : Mat ℂ (g + g)) i j, Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single j 1 = M i j := by
    intro M i j; simp [single_dotProduct, mulVec, dotProduct_single]
  show Oᵀ * StandardAlternatingMatrix₂ ℂ g * O = _
  ext i j
  rw [← key (Oᵀ * StandardAlternatingMatrix₂ ℂ g * O), ← key ((2 * Real.pi * I : ℂ) • StandardAlternatingMatrix₂ ℂ g), symplectic_form_eq_top_bot_blocks, hO,
    smul_mulVec, dotProduct_smul, dotProduct_symplecticMatrix_mulVec₂, smul_eq_mul]

lemma two_mul_pi_mul_I_ne_zero₂ : (2 * Real.pi * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

theorem Leg.isUnit (h : Leg O) : IsUnit O := by
  rw [← mulVec_injective_iff_isUnit]
  intro a b hab
  have hd : O *ᵥ (a - b) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.mpr hab
  have ht : top O *ᵥ (a - b) = 0 := by rw [← firstHalf_mulVec, hd]; rfl
  have hb : bot O *ᵥ (a - b) = 0 := by rw [← secondHalf_mulVec, hd]; rfl
  have key : ∀ w, fs (a - b) ⬝ᵥ sn w - sn (a - b) ⬝ᵥ fs w = 0 := fun w => by
    have := top_bot_blocks_of_legendre_relation h (a - b) w
    rw [ht, hb, zero_dotProduct, zero_dotProduct, sub_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left two_mul_pi_mul_I_ne_zero₂
  rw [← sub_eq_zero]
  funext i
  induction i using Fin.addCases with
  | left m =>
    have := key (Fin.append 0 (Pi.single m 1))
    rw [firstHalf_append₂, secondHalf_append₂, dotProduct_single, dotProduct_zero, sub_zero, mul_one] at this
    exact this
  | right m =>
    have := key (Fin.append (Pi.single m 1) 0)
    rw [firstHalf_append₂, secondHalf_append₂, dotProduct_single, dotProduct_zero, zero_sub, mul_one,
      neg_eq_zero] at this
    exact this

lemma periodMatrix_mulVec_eq (u : Fin (g + g) → ℂ) : NormalizedPeriodMatrix Z *ᵥ u = Z *ᵥ fs u + sn u := by
  funext i
  simp [NormalizedPeriodMatrix, mulVec, dotProduct, Fin.sum_univ_add, fs, sn, Pi.single_apply, append_addNat_apply]

lemma top_block_standard_frame : top (O₀ Z) = NormalizedPeriodMatrix Z := by
  ext i j
  induction j using Fin.addCases with
  | left m => simp [top, O₀, blk, NormalizedPeriodMatrix, Matrix.reindex_apply]
  | right m => simp [top, O₀, blk, NormalizedPeriodMatrix, Matrix.reindex_apply, finSumFinEquiv_symm_addNat₂, append_addNat_apply,
      Pi.single_apply, Matrix.one_apply, eq_comm]

lemma bot_block_standard_frame_mulVec (u : Fin (g + g) → ℂ) :
    bot (O₀ Z) *ᵥ u = (-(2 * Real.pi * I : ℂ)) • fs u := by
  funext i
  simp [bot, O₀, blk, Matrix.reindex_apply, mulVec, dotProduct, Fin.sum_univ_add, fs, Matrix.one_apply,
    finSumFinEquiv_symm_addNat₂]

theorem frame_O₀ (h : Sieg Z) : Frame Z (O₀ Z) := by
  refine ⟨legendre_relation_of_top_bot_blocks fun u w => ?_, 1, by rw [top_block_standard_frame, Matrix.one_mul]⟩
  rw [top_block_standard_frame, periodMatrix_mulVec_eq, periodMatrix_mulVec_eq, bot_block_standard_frame_mulVec, bot_block_standard_frame_mulVec]
  have hs : (Z *ᵥ fs u) ⬝ᵥ fs w = fs u ⬝ᵥ (Z *ᵥ fs w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.1.eq]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hs]; ring

lemma top_block_mul (O M : Mat ℂ (g + g)) : top (O * M) = top O * M := by
  ext i j; simp [top, Matrix.mul_apply]
lemma bot_block_mul (O M : Mat ℂ (g + g)) : bot (O * M) = bot O * M := by
  ext i j; simp [bot, Matrix.mul_apply]
lemma ofReal_mulVec_ofReal (T : Mat ℝ n) (x : Fin n → ℝ) : cx T *ᵥ rc x = rc (T *ᵥ x) := by
  funext i; simp [cx, rc, mulVec, dotProduct]

theorem frameTranslate_mul (T : Mat ℝ (g + g)) (x f) : tx (O * cx T) x f = tx O (T *ᵥ x) f := by
  funext b
  simp only [tx, top_block_mul, bot_block_mul, ← mulVec_mulVec, ofReal_mulVec_ofReal]

lemma ofReal_symplecticForm (x y : Fin (g + g) → ℝ) :
    ((RealAlternatingForm x y : ℝ) : ℂ) = fs (rc x) ⬝ᵥ sn (rc y) - sn (rc x) ⬝ᵥ fs (rc y) := by
  rw [RealAlternatingForm, dotProduct_symplecticMatrix_mulVec₂]; simp [dotProduct, fs, sn, rc]

theorem frameTranslate_frameTranslate (h : Leg O) (x y f b) :
    tx O x (tx O y f) b = ee (RealAlternatingForm y x / 2) * tx O (x + y) f b := by
  have hl := top_bot_blocks_of_legendre_relation h (rc y) (rc x)
  rw [← ofReal_symplecticForm] at hl
  simp only [tx, ee, realCast_vector_add, mulVec_add]
  set X := top O *ᵥ rc x
  set Y := top O *ᵥ rc y
  set P := bot O *ᵥ rc x
  set Q := bot O *ᵥ rc y
  rw [show Y + (X + b) = X + Y + b by abel]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_add]
  rw [dotProduct_comm Y P] at hl
  push_cast
  linear_combination (1 / 2 : ℂ) * hl


theorem frameTranslate_holomorphicTheta_zero (h : Sieg Z) (y x) : tx (O₀ Z) x (hth Z y) 0 = tr y (thetaConstantWithChar Z) x := by
  have hE := ofReal_symplecticForm y x
  simp only [firstHalf_realCast, secondHalf_ofReal] at hE
  have hsym : ∀ u v : Fin g → ℂ, u ⬝ᵥ Z *ᵥ v = v ⬝ᵥ Z *ᵥ u := fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.1.eq, dotProduct_comm]
  simp only [tx, tr, hth, thetaConstantWithChar, ee, add_zero, top_block_standard_frame, periodMatrix_mulVec_eq, bot_block_standard_frame_mulVec,
    firstHalf_realCast, secondHalf_ofReal, firstHalf_add₂, secondHalf_add₂, realCast_vector_add]
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  rw [hE]
  have e1 := hsym (rc (fs x)) (zc l)
  have e2 := hsym (rc (fs x)) (rc (fs y))
  have e3 := dotProduct_comm (rc (fs x)) (rc (sn y))
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    mulVec_add, smul_add]
  linear_combination (-(Real.pi * I : ℂ)) * (e1 + e2 + e3)

lemma mulVec_append_zero_left {m : ℕ} (M : Matrix (Fin m) (Fin (g + g)) ℂ) (p : Fin g → ℂ) :
    M *ᵥ Fin.append 0 p = (M.submatrix id (Fin.natAdd g)) *ᵥ p := by
  funext i; simp [mulVec, dotProduct, Fin.sum_univ_add, append_addNat_apply]

theorem Frame.isSec (h : Frame Z O) (s : Sieg Z) {f} (hf : Differentiable ℂ f) :
    IsSec Z fun x => tx O x f 0 := by
  obtain ⟨hL, A, hA⟩ := h
  set C := (bot O).submatrix id (Fin.natAdd g) with hC
  refine ⟨fun p => cexp (-(1 / 2 : ℂ) * ((C *ᵥ p) ⬝ᵥ (A *ᵥ p))) * f (A *ᵥ p), ?_, fun x => ?_⟩
  · have hlin : ∀ M : Mat ℂ g, Differentiable ℂ fun p : Fin g → ℂ => M *ᵥ p := fun M => by
      refine differentiable_pi.2 fun i => ?_
      simp only [mulVec, dotProduct]
      fun_prop
    have hd : Differentiable ℂ fun p : Fin g → ℂ => (C *ᵥ p) ⬝ᵥ (A *ᵥ p) := by
      simp only [dotProduct]
      exact Differentiable.fun_sum fun i _ =>
        ((differentiable_pi.1 (hlin C)) i).mul ((differentiable_pi.1 (hlin A)) i)
    exact ((hd.const_mul _).cexp).mul (hf.comp (hlin A))
  · set p := NormalizedPeriodMatrix Z *ᵥ rc x with hp
    set k := rc x - Fin.append 0 p with hk
    have hPj : NormalizedPeriodMatrix Z *ᵥ Fin.append 0 p = p := by
      rw [periodMatrix_mulVec_eq, firstHalf_append₂, secondHalf_append₂, mulVec_zero, zero_add]
    have hTk : top O *ᵥ k = 0 := by
      rw [hA, ← mulVec_mulVec, hk, mulVec_sub, hPj, ← hp, sub_self, mulVec_zero]
    have hTj : top O *ᵥ Fin.append 0 p = A *ᵥ p := by rw [hA, ← mulVec_mulVec, hPj]
    have hTx : top O *ᵥ rc x = A *ᵥ p := by rw [hA, ← mulVec_mulVec]
    have hBx : bot O *ᵥ rc x = bot O *ᵥ k + C *ᵥ p := by
      rw [hk, mulVec_sub, mulVec_append_zero_left, sub_add_cancel]
    have hfk : fs k = rc (fs x) := by rw [hk, firstHalf_sub, firstHalf_append₂, sub_zero]; rfl
    have hl := top_bot_blocks_of_legendre_relation hL k (Fin.append 0 p)
    rw [hTk, hTj, firstHalf_append₂, secondHalf_append₂, zero_dotProduct, dotProduct_zero, sub_zero, zero_sub,
      hfk] at hl
    simp only [tx, add_zero]
    rw [hBx, hTx, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [add_dotProduct, dotProduct_smul, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * hl

lemma periodMatrix_mulVec_ofReal_surjective (s : Sieg Z) (w : Fin g → ℂ) : ∃ x : Fin (g + g) → ℝ, NormalizedPeriodMatrix Z *ᵥ rc x = w := by
  obtain ⟨x₁, hx₁⟩ := (mulVec_surjective_iff_isUnit.mpr s.2.isUnit) fun i => (w i).im
  refine ⟨Fin.append x₁ ((fun i => (w i).re) - (Z.map re) *ᵥ x₁), ?_⟩
  rw [periodMatrix_mulVec_eq, firstHalf_realCast, secondHalf_ofReal, firstHalf_append₂, secondHalf_append₂]
  funext i
  have h1 := congrFun hx₁ i
  apply Complex.ext
  · simp [mulVec, dotProduct, rc, Complex.re_sum]
  · simpa [mulVec, dotProduct, rc, Complex.im_sum] using h1

theorem Frame.onto (h : Frame Z O) (s : Sieg Z) (v) : ∃ x, top O *ᵥ rc x = v := by
  obtain ⟨hL, A, hA⟩ := h
  have key : ∀ a b : Fin g → ℂ, (A *ᵥ a) ⬝ᵥ (bot O *ᵥ Fin.append b (-(Z *ᵥ b)))
      = -(2 * Real.pi * I : ℂ) * (a ⬝ᵥ b) := by
    intro a b
    have hl := top_bot_blocks_of_legendre_relation hL (Fin.append 0 a) (Fin.append b (-(Z *ᵥ b)))
    have h0 : NormalizedPeriodMatrix Z *ᵥ Fin.append b (-(Z *ᵥ b)) = 0 := by
      rw [periodMatrix_mulVec_eq, firstHalf_append₂, secondHalf_append₂, add_neg_cancel]
    have hT : top O *ᵥ Fin.append 0 a = A *ᵥ a := by
      rw [hA, ← mulVec_mulVec, periodMatrix_mulVec_eq, firstHalf_append₂, secondHalf_append₂, mulVec_zero, zero_add]
    rw [hT, hA, ← mulVec_mulVec, h0, mulVec_zero, dotProduct_zero, sub_zero] at hl
    simp only [firstHalf_append₂, secondHalf_append₂, zero_dotProduct, zero_sub] at hl
    rw [hl]; ring
  have hinj : Function.Injective A.mulVec := by
    intro a a' haa
    have hz : A *ᵥ (a - a') = 0 := by rw [mulVec_sub]; exact sub_eq_zero.mpr haa
    funext m
    have h1 := key (a - a') (Pi.single m 1)
    rw [hz, zero_dotProduct, dotProduct_single, mul_one, neg_mul, eq_comm, neg_eq_zero] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left two_mul_pi_mul_I_ne_zero₂)
  obtain ⟨a, ha⟩ := (mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp hinj)) v
  obtain ⟨x, hx⟩ := periodMatrix_mulVec_ofReal_surjective s a
  exact ⟨x, by rw [hA, ← mulVec_mulVec, hx, ha]⟩


noncomputable def dotProductLinearForm₂ (t : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ i, t i • (ContinuousLinearMap.proj i : (Fin g → ℂ) →L[ℂ] ℂ)

lemma dotProductLinearForm_apply (t w : Fin g → ℂ) : dotProductLinearForm₂ t w = t ⬝ᵥ w := by
  simp [dotProductLinearForm₂, dotProduct]

lemma norm_dotProductLinearForm_le (t : Fin g → ℝ) : ‖dotProductLinearForm₂ (rc t)‖ ≤ ∑ i, |t i| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [dotProductLinearForm_apply, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simp only [rc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (abs_nonneg _)

lemma gaussian_exponent_add_abs_le {H K s : ℝ} (hH : 0 < H) :
    -(Real.pi * s ^ 2 / H) + K * |s| ≤ -(Real.pi * s ^ 2 / (2 * H)) + K ^ 2 * H / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  have key : Real.pi * s ^ 2 / (2 * H) + K ^ 2 * H / (2 * Real.pi) - K * |s|
      = (Real.pi * |s| - K * H) ^ 2 / (2 * Real.pi * H) := by
    rw [← sq_abs s]; field_simp; ring
  have h0 : 0 ≤ (Real.pi * |s| - K * H) ^ 2 / (2 * Real.pi * H) := by positivity
  have e : Real.pi * s ^ 2 / H = Real.pi * s ^ 2 / (2 * H) + Real.pi * s ^ 2 / (2 * H) := by
    field_simp; ring
  linarith

lemma theta_term_le_prod_gaussian {H R : ℝ} (hH : 1 ≤ H) (h : Reg H Z) (hR : 0 ≤ R) (t : Fin g → ℝ) (w : ℂ)
    (hw : w.im = 0) (v : Fin g → ℂ) (hv : ‖v‖ ≤ R) :
    ‖cexp (Real.pi * I * (rc t ⬝ᵥ Z *ᵥ rc t + w + 2 * dotProductLinearForm₂ (rc t) v))‖ * (1 + ∑ i, |t i|)
      ≤ ∏ i, (Real.exp ((2 * Real.pi * R + 1) ^ 2 * H / (2 * Real.pi)) *
          Real.exp (-(Real.pi * t i ^ 2 / (2 * H)))) := by
  have hH0 : 0 < H := by linarith
  have hS0 : 0 ≤ ∑ i, |t i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hX : ‖dotProductLinearForm₂ (rc t) v‖ ≤ (∑ i, |t i|) * R :=
    ((dotProductLinearForm₂ (rc t)).le_opNorm v).trans (mul_le_mul (norm_dotProductLinearForm_le t) hv (norm_nonneg _) hS0)
  have hn : ‖(Real.pi * I : ℂ) * (2 * dotProductLinearForm₂ (rc t) v)‖ = 2 * Real.pi * ‖dotProductLinearForm₂ (rc t) v‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
    ring
  have h2 : ‖cexp ((Real.pi * I : ℂ) * (2 * dotProductLinearForm₂ (rc t) v))‖
      ≤ Real.exp (2 * Real.pi * ((∑ i, |t i|) * R)) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [hn]; gcongr
  have h1 := exp_neg_im_form_le_exp_neg_dotProduct hH0 h t
  have h3 : 1 + ∑ i, |t i| ≤ Real.exp (∑ i, |t i|) := by
    linarith [Real.add_one_le_exp (∑ i, |t i|)]
  rw [mul_add ((Real.pi : ℂ) * I), Complex.exp_add, norm_mul, norm_cexp_quadratic_form _ _ _ hw]
  calc _ ≤ Real.exp (-(Real.pi * (t ⬝ᵥ t) / H)) * Real.exp (2 * Real.pi * ((∑ i, |t i|) * R))
          * Real.exp (∑ i, |t i|) := by gcongr
    _ = ∏ i, Real.exp (-(Real.pi * t i ^ 2 / H) + (2 * Real.pi * R + 1) * |t i|) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sum, dotProduct_self_eq_sum_sq]
        congr 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div,
          ← Finset.mul_sum]
        ring
    _ ≤ _ := by
        refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr ((gaussian_exponent_add_abs_le hH0).trans (le_of_eq (by ring)))

theorem holomorphicTheta_differentiable (h : Sieg Z) (y) : Differentiable ℂ (hth Z y) := by
  obtain ⟨H, hH, hr⟩ := Sieg.exists_reg h
  intro v₀
  have hR0 : 0 ≤ ‖v₀‖ + 1 := by positivity
  let F : (Fin g → ℤ) → (Fin g → ℂ) → ℂ := fun l v => cexp (Real.pi * I *
    (rc (shiftedIntegerVector l (fs y)) ⬝ᵥ Z *ᵥ rc (shiftedIntegerVector l (fs y)) + ((2 : ℂ) • zc l + rc (fs y)) ⬝ᵥ rc (sn y)
      + 2 * dotProductLinearForm₂ (rc (shiftedIntegerVector l (fs y))) v))
  have hF : hth Z y = fun v => ∑' l, F l v := by
    funext v
    simp only [hth, F, dotProductLinearForm_apply, intVector_add_realVector_eq_shifted]
  have hb : ∀ l, ∀ v ∈ Metric.ball v₀ 1, ‖F l v‖ * (1 + ∑ i, |shiftedIntegerVector l (fs y) i|)
      ≤ ∏ i, (Real.exp ((2 * Real.pi * (‖v₀‖ + 1) + 1) ^ 2 * H / (2 * Real.pi)) *
          gaussianWeightOneVariable (2 * H) (fs y i) (l i)) := by
    intro l v hv
    have hv' : ‖v‖ ≤ ‖v₀‖ + 1 := by
      have h1 := mem_ball_iff_norm.mp hv
      have h2 := norm_sub_norm_le v v₀
      linarith
    exact theta_term_le_prod_gaussian hH hr hR0 (shiftedIntegerVector l (fs y)) _ (theta_linear_part_im_eq_zero l (fs y) (sn y)) v hv'
  have hu0 : Summable fun l : Fin g → ℤ => ∏ i, (Real.exp ((2 * Real.pi * (‖v₀‖ + 1) + 1) ^ 2 * H /
      (2 * Real.pi)) * gaussianWeightOneVariable (2 * H) (fs y i) (l i)) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (gaussian_sum_bound (by linarith) (fs y)).1.summable.mul_left _
  have hderiv : ∀ l v, HasFDerivAt (F l)
      (F l v • ((Real.pi * I : ℂ) • ((2 : ℂ) • dotProductLinearForm₂ (rc (shiftedIntegerVector l (fs y)))))) v := fun l v =>
    ((((dotProductLinearForm₂ (rc (shiftedIntegerVector l (fs y)))).hasFDerivAt.const_mul (2 : ℂ)).const_add _).const_mul
      (Real.pi * I : ℂ)).cexp
  have hpi : ‖(Real.pi * I : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
  have h2n : ‖(2 : ℂ)‖ = 2 := by simp
  have hbound : ∀ l, ∀ v ∈ Metric.ball v₀ 1,
      ‖F l v • ((Real.pi * I : ℂ) • ((2 : ℂ) • dotProductLinearForm₂ (rc (shiftedIntegerVector l (fs y)))))‖
        ≤ 2 * Real.pi * ∏ i, (Real.exp ((2 * Real.pi * (‖v₀‖ + 1) + 1) ^ 2 * H / (2 * Real.pi)) *
          gaussianWeightOneVariable (2 * H) (fs y i) (l i)) := by
    intro l v hv
    have hL := norm_dotProductLinearForm_le (shiftedIntegerVector l (fs y))
    have hS0 : 0 ≤ ∑ i, |shiftedIntegerVector l (fs y) i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [norm_smul, norm_smul, norm_smul, hpi, h2n]
    calc ‖F l v‖ * (Real.pi * (2 * ‖dotProductLinearForm₂ (rc (shiftedIntegerVector l (fs y)))‖))
        ≤ ‖F l v‖ * (Real.pi * (2 * (1 + ∑ i, |shiftedIntegerVector l (fs y) i|))) := by
          gcongr; linarith
      _ = 2 * Real.pi * (‖F l v‖ * (1 + ∑ i, |shiftedIntegerVector l (fs y) i|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb l v hv) (by positivity)
  have hf0 : Summable fun l => F l v₀ := by
    refine Summable.of_norm_bounded hu0 fun l => ?_
    have hS0 : 0 ≤ ∑ i, |shiftedIntegerVector l (fs y) i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    exact (le_mul_of_one_le_right (norm_nonneg _) (by linarith)).trans
      (hb l v₀ (Metric.mem_ball_self one_pos))
  have key := hasFDerivAt_tsum_of_isPreconnected (hu0.mul_left (2 * Real.pi)) Metric.isOpen_ball
    (convex_ball v₀ 1).isPreconnected (fun l v _ => hderiv l v) hbound
    (Metric.mem_ball_self one_pos) hf0 (Metric.mem_ball_self one_pos)
  rw [hF]
  exact key.differentiableAt

end MumfordTateTateForms.AH
