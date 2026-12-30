import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Branches
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.CriticalValues

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.Extremal
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {g : ℕ} {τ : Pt g} {ℓ ℓ' p q : SymplecticIndex g → ℂ} {T : ℂ → Pt g} {s : ℂ}

theorem continuousAt_im_inv (hτ : τ ∈ siegel g) : ContinuousAt (fun σ : Pt g => (σ.map Complex.im)⁻¹) τ :=
  (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hτ.2.det_pos.ne')).comp
    (continuous_id.matrix_map Complex.continuous_im).continuousAt

theorem apply_inr_eq (h : ℓ ᵥ* omR τ = 0) (j : Fin g) : ℓ (.inr j) = -∑ i, ℓ (.inl i) * τ i j :=
  eq_neg_of_add_eq_zero_right (by simpa [omR, vecMul, dotProduct, one_apply] using congrFun h j)

theorem comp_inl_vecMul_periodLeft (h : ℓ ᵥ* omR τ = 0) : (ℓ ∘ Sum.inl) ᵥ* omL τ = ℓ := by
  ext (j | j) <;> simp [omL, vecMul, dotProduct, one_apply, apply_inr_eq h]

def symplecticForm (ℓ ℓ' : SymplecticIndex g → ℂ) : ℂ := ℓ ⬝ᵥ J (Fin g) ℂ *ᵥ ℓ'

theorem symplecticForm_eq (ℓ ℓ' : SymplecticIndex g → ℂ) :
    symplecticForm ℓ ℓ' = ∑ i, ℓ (.inr i) * ℓ' (.inl i) - ∑ i, ℓ (.inl i) * ℓ' (.inr i) := by
  simp [symplecticForm, J, mulVec, dotProduct, one_apply, neg_add_eq_sub]

theorem symplecticForm_add_smul (p q p' q' : SymplecticIndex g → ℂ) (s t : ℂ) :
    symplecticForm (p + s • q) (p' + t • q') = symplecticForm p p' + t * symplecticForm p q' +
      s * symplecticForm q p' + s * t * symplecticForm q q' := by
  simp [symplecticForm, mulVec_add, mulVec_smul]
  ring

theorem symplecticForm_eq_sum {σ : Fin g → Fin g → ℂ} (h : ℓ ᵥ* omR τ = 0)
    (h' : ∀ i, ℓ' (.inr i) = -∑ j, ℓ' (.inl j) * σ i j) :
    symplecticForm ℓ ℓ' = ∑ i, ∑ j, ℓ (.inl i) * (σ i j - τ i j) * ℓ' (.inl j) := by
  simp only [symplecticForm_eq, apply_inr_eq h, h', ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem symplecticForm_eq_zero (hτ : τ ∈ siegel g) (h : ℓ ᵥ* omR τ = 0) (h' : ℓ' ᵥ* omR τ = 0) :
    symplecticForm ℓ ℓ' = 0 := by
  rw [symplecticForm_eq_sum (σ := fun i j => τ i j) h fun i => by simp only [apply_inr_eq h', hτ.1.apply i]]
  simp

def hodgeNormSq (ℓ : SymplecticIndex g → ℂ) : ℝ := ‖symplecticForm ℓ (star ℓ)‖

theorem sq_le_inv_apply_mul {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) (v : Fin g → ℝ) (i : Fin g) :
    v i ^ 2 ≤ Y⁻¹ i i * (v ⬝ᵥ Y *ᵥ v) := by
  obtain ⟨w, hw, hi⟩ : ∃ w, Y *ᵥ w = Pi.single i 1 ∧ w i = Y⁻¹ i i :=
    ⟨Y⁻¹ *ᵥ Pi.single i 1, by rw [mulVec_mulVec, mul_nonsing_inv _ hY.det_pos.ne'.isUnit, one_mulVec], by simp⟩
  have hwv : w ⬝ᵥ Y *ᵥ v = v i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, show Yᵀ = Y from hY.1, hw, single_one_dotProduct]
  have := discrim_le_zero (a := Y⁻¹ i i) (b := 2 * v i) (c := v ⬝ᵥ Y *ᵥ v) fun t => by
    have := hY.posSemidef.dotProduct_mulVec_nonneg (v + t • w)
    simp [mulVec_add, mulVec_smul, hw, hwv, hi] at this
    linarith
  rw [discrim] at this
  linarith

theorem norm_apply_inl_le (hτ : τ ∈ siegel g) (h : ℓ ᵥ* omR τ = 0) (i : Fin g) :
    ‖ℓ (.inl i)‖ ≤ √(hodgeNormSq ℓ) * √((τ.map Complex.im)⁻¹ i i) := by
  let x (i : Fin g) := (ℓ (.inl i)).re
  let y (i : Fin g) := (ℓ (.inl i)).im
  have e : (symplecticForm ℓ (star ℓ)).im =
      -2 * (x ⬝ᵥ τ.map Complex.im *ᵥ x + y ⬝ᵥ τ.map Complex.im *ᵥ y) := by
    rw [symplecticForm_eq_sum (σ := fun i j => conj (τ i j)) h fun i => by
      simp [apply_inr_eq h, hτ.1.apply i]]
    simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [x, y]
    ring
  have h0 : 0 ≤ (τ.map Complex.im)⁻¹ i i := hτ.2.inv.diag_pos.le
  have h1 := mul_le_mul_of_nonneg_left (abs_le.1 (Complex.abs_im_le_norm (symplecticForm ℓ (star ℓ)))).1 h0
  rw [e] at h1
  rw [← Real.sqrt_mul' _ h0, Complex.norm_eq_sqrt_sq_add_sq, hodgeNormSq]
  refine Real.sqrt_le_sqrt (show x i ^ 2 + y i ^ 2 ≤ _ from ?_)
  linarith [sq_le_inv_apply_mul hτ.2 x i, sq_le_inv_apply_mul hτ.2 y i, sq_nonneg (x i), sq_nonneg (y i)]

theorem hodgeNormSq_eq_zero (hτ : τ ∈ siegel g) (h : ℓ ᵥ* omR τ = 0) : hodgeNormSq ℓ = 0 ↔ ℓ = 0 := by
  refine ⟨fun h0 => ?_, fun h0 => by simp [h0, hodgeNormSq, symplecticForm]⟩
  have : ℓ ∘ Sum.inl = 0 := funext fun i => by simpa [h0] using norm_apply_inl_le hτ h i
  rw [← comp_inl_vecMul_periodLeft h, this, zero_vecMul]

def coefficientBound (τ : Pt g) : ℝ := ∑ i, √((τ.map Complex.im)⁻¹ i i)

theorem continuousAt_coefficientBound (hτ : τ ∈ siegel g) : ContinuousAt coefficientBound τ :=
  (by fun_prop : Continuous fun Y : Matrix (Fin g) (Fin g) ℝ => ∑ i, √(Y i i)).continuousAt.comp
    (continuousAt_im_inv hτ)

theorem norm_dotProduct_le (hτ : τ ∈ siegel g) (h : ℓ ᵥ* omR τ = 0) {z : Fin g → ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖(ℓ ∘ Sum.inl) ⬝ᵥ z‖ ≤ √(hodgeNormSq ℓ) * coefficientBound τ * M := by
  rw [coefficientBound, Finset.mul_sum, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ =>
    norm_mul_le_of_le (norm_apply_inl_le hτ h i) ((norm_le_pi_norm z i).trans hz)

def transport (γ : Sp g) (ℓ : SymplecticIndex g → ℂ) : SymplecticIndex g → ℂ := ℓ ᵥ* γ⁻¹.1.map (Int.cast : ℤ → ℂ)

theorem transport_add_smul (γ : Sp g) : transport γ p + s • transport γ q = transport γ (p + s • q) := by
  simp only [transport, add_vecMul, smul_vecMul]

theorem star_transport (γ : Sp g) : star (transport γ ℓ) = transport γ (star ℓ) := by
  ext i
  simp [transport, vecMul, dotProduct]

theorem map_inv_mul_map (R : Type) [CommRing R] (γ : Sp g) :
    γ⁻¹.1.map (Int.cast : ℤ → R) * γ.1.map (Int.cast : ℤ → R) = 1 :=
  map_mul_eq_one (Int.castRingHom R).mapMatrix (congrArg Subtype.val (inv_mul_cancel γ))

theorem transport_vecMul (γ : Sp g) : transport γ ℓ ᵥ* γ.1.map (Int.cast : ℤ → ℂ) = ℓ := by
  rw [transport, vecMul_vecMul, map_inv_mul_map, vecMul_one]

theorem transport_ne_zero (γ : Sp g) (h : ℓ ≠ 0) : transport γ ℓ ≠ 0 := fun h0 =>
  h (by rw [← transport_vecMul (ℓ := ℓ) γ, h0, zero_vecMul])

theorem transport_vecMul_periodRight (γ : Sp g) (hτ : τ ∈ siegel g) (h : ℓ ᵥ* omR τ = 0) :
    transport γ ℓ ᵥ* omR (act γ.1 τ) = 0 := by
  have : γ.1.map (Int.cast : ℤ → ℂ) * omR τ * (SiegelZilberPink.den γ.1 τ)⁻¹ = omR (act γ.1 τ) := by
    rw [← fromBlocks_toBlocks (γ.1.map (Int.cast : ℤ → ℂ)), omR, fromBlocks_mul_fromRows, fromRows_mul,
      Matrix.mul_one, Matrix.mul_one]
    exact congrArg _ (mul_nonsing_inv _ (((L2_holds g).2.1 γ).2 τ hτ).1.isUnit)
  rw [← this, ← vecMul_vecMul, ← vecMul_vecMul, transport_vecMul, h, zero_vecMul]

structure IsDisc (T : ℂ → Pt g) : Prop where
  analyticAt : ∀ {s}, s ∈ ball (0 : ℂ) 1 → AnalyticAt ℂ T s
  mem : ∀ {s}, s ∈ ball (0 : ℂ) 1 → T s ∈ siegel g

theorem IsDisc.act (hT : IsDisc T) (γ : Sp g) : IsDisc fun s => act γ.1 (T s) :=
  ⟨fun hs => (analyticAt_act γ (hT.mem hs)).comp (hT.analyticAt hs), fun hs => act_mem γ (hT.mem hs)⟩

theorem rho_mul_norm_deriv_le {f f' : ℂ → ℂ} (hf : ∀ t ∈ ball (0 : ℂ) 1, HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ ball (0 : ℂ) 1, 0 < (f t).im) (hs : s ∈ ball (0 : ℂ) 1) :
    rho s * ‖f' s‖ ≤ 4 * ‖f s‖ := by
  have hs1 : 0 < 1 - ‖s‖ := by simpa using hs
  have hsub : ball s (1 - ‖s‖) ⊆ ball 0 1 := ball_subset_ball' (by simp)
  have hne (t) (ht : t ∈ ball (0 : ℂ) 1) : f t - conj (f s) ≠ 0 := fun h =>
    (add_pos (hpos t ht) (hpos s hs)).ne' (by simpa using congrArg Complex.im h)
  have hd (t) (ht : t ∈ ball (0 : ℂ) 1) :=
    ((hf t ht).sub_const (f s)).fun_div ((hf t ht).sub_const (conj (f s))) (hne t ht)
  have := Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := 1)
    (fun t ht => (hd t (hsub ht)).differentiableAt.differentiableWithinAt) (fun t ht => by
      simp only [sub_self, zero_div, mem_closedBall_zero_iff, norm_div]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      simp only [Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im]
      exact Real.sqrt_le_sqrt (by linarith [mul_pos (hpos t (hsub ht)) (hpos s hs)])) hs1
  rw [(hd s hs).deriv, sub_self, zero_mul, sub_zero, sq, mul_div_mul_right _ _ (hne s hs), norm_div,
    div_le_div_iff₀ (norm_pos_iff.2 (hne s hs)) hs1] at this
  rw [rho]
  linarith [norm_sub_le (f s) (conj (f s)), Complex.norm_conj (f s),
    mul_nonneg (norm_nonneg (f' s)) (sq_nonneg (1 - ‖s‖))]

theorem IsDisc.norm_deriv_le (hT : IsDisc T) (hs : s ∈ ball (0 : ℂ) 1) :
    ‖(rho s : ℂ) • deriv T s‖ ≤ 12 * ‖T s‖ := by
  have hd (i j t) (ht : t ∈ ball (0 : ℂ) 1) : HasDerivAt (fun t => T t i j) (deriv T t i j) t :=
    hasDerivAt_pi.1 (hasDerivAt_pi.1 (hT.analyticAt ht).differentiableAt.hasDerivAt i) j
  have hdiag (i) := rho_mul_norm_deriv_le (hd i i) (fun t ht => (hT.mem ht).2.diag_pos (i := i)) hs
  refine (norm_le_iff (by positivity)).2 fun i j => ?_
  have hsum := rho_mul_norm_deriv_le
    (fun t ht => (((hd i j t ht).const_mul 2).fun_add (hd i i t ht)).fun_add (hd j j t ht)) (fun t ht => by
      have := (hT.mem ht).2.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun h => by
        simpa [Finset.sum_add_distrib] using congrArg (∑ k, · k) h
      simp [mulVec_add, (hT.mem ht).1.apply i j] at this ⊢
      linarith) hs
  have h1 (a b c : ℂ) : 2 * ‖a‖ ≤ ‖2 * a + b + c‖ + ‖b‖ + ‖c‖ := by
    have : ‖2 * a‖ = 2 * ‖a‖ := by simp
    linarith [norm_le_add_norm_add (2 * a) b, norm_le_add_norm_add (2 * a + b) c]
  have h2 : ‖2 * T s i j + T s i i + T s j j‖ ≤ 2 * ‖T s i j‖ + ‖T s i i‖ + ‖T s j j‖ :=
    norm_add₃_le.trans (by simp)
  have h3 (i j) : ‖T s i j‖ ≤ ‖T s‖ := norm_entry_le_entrywise_sup_norm _
  rw [Matrix.smul_apply, norm_smul, Complex.norm_of_nonneg (rho_pos hs).le]
  linarith [mul_le_mul_of_nonneg_left (h1 (deriv T s i j) (deriv T s i i) (deriv T s j j)) (rho_pos hs).le,
    hdiag i, hdiag j, h3 i j, h3 i i, h3 j j]

end MainClauses.AnabelianReciprocity.Forms.Hecke.Extremal
