import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.LineShift
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.DeterminantLineShift
open ArtinGalois.AW

variable {h : ℕ}

def StripEdgeRegion (A : Finset (Fin h)) (a b : ℝ) : Set (Fin h → ℂ) :=
  {z | ∀ k, if k ∈ A then a ≤ (z k).re ∧ (z k).re ≤ b else (z k).re = b}

def L (c : Fin h → ℝ) (t : Fin h → ℝ) : Fin h → ℂ := fun k => c k + t k * I

def integrableProductWeight (z : Fin h → ℂ) : ℝ := ∏ k, (1 + (z k).im ^ 2)⁻¹

theorem continuous_L (c : Fin h → ℝ) : Continuous (L c) := by unfold L; fun_prop

theorem wgt_L_eq_prod_inv_one_add_sq (c t : Fin h → ℝ) : integrableProductWeight (L c t) = ∏ k, (1 + t k ^ 2)⁻¹ := by simp [integrableProductWeight, L]

theorem integral_prod_inv_one_add_sq : ∫ t : Fin h → ℝ, ∏ k, (1 + t k ^ 2)⁻¹ = Real.pi ^ h := by
  rw [integral_fintype_prod_volume_eq_prod (f := fun (_ : Fin h) (x : ℝ) => (1 + x ^ 2)⁻¹)]
  simp

theorem integrable_prod_inv_one_add_sq : Integrable fun t : Fin h → ℝ => ∏ k, (1 + t k ^ 2)⁻¹ :=
  Integrable.fintype_prod (f := fun (_ : Fin h) (x : ℝ) => (1 + x ^ 2)⁻¹)
    fun _ => integrable_inv_one_add_sq

theorem integrable_line (A : Finset (Fin h)) (a b M : ℝ) (Φ : (Fin h → ℂ) → ℂ)
    (hc : ContinuousOn Φ (StripEdgeRegion A a b)) (hb : ∀ z ∈ StripEdgeRegion A a b, ‖Φ z‖ ≤ M * integrableProductWeight z)
    (c : Fin h → ℝ) (hcR : ∀ t, L c t ∈ StripEdgeRegion A a b) : Integrable fun t => Φ (L c t) :=
  Integrable.mono' (integrable_prod_inv_one_add_sq.const_mul M)
    (hc.comp_continuous (continuous_L c) hcR).aestronglyMeasurable
    (Eventually.of_forall fun t => by rw [← wgt_L_eq_prod_inv_one_add_sq c t]; exact hb _ (hcR t))

theorem move_one {n : ℕ} (A : Finset (Fin (n + 1))) (a b M : ℝ) (hab : a ≤ b)
    (Φ : (Fin (n + 1) → ℂ) → ℂ) (hc : ContinuousOn Φ (StripEdgeRegion A a b))
    (hb : ∀ z ∈ StripEdgeRegion A a b, ‖Φ z‖ ≤ M * integrableProductWeight z)
    (hd : ∀ z ∈ StripEdgeRegion A a b, ∀ k ∈ A,
      DifferentiableOn ℂ (fun w => Φ (Function.update z k w)) {w | a < w.re ∧ w.re < b})
    (c : Fin (n + 1) → ℝ) (hcR : ∀ t, L c t ∈ StripEdgeRegion A a b) (k : Fin (n + 1)) (hk : k ∈ A)
    (hck : c k = b) :
    ∫ t, Φ (L c t) = ∫ t, Φ (L (Function.update c k a) t) := by
  have upd : ∀ z ∈ StripEdgeRegion A a b, ∀ w : ℂ, a ≤ w.re → w.re ≤ b → Function.update z k w ∈ StripEdgeRegion A a b := by
    intro z hz w h1 h2 l
    rcases eq_or_ne l k with rfl | hl
    · simp [hk, h1, h2]
    · simpa [hl] using hz l
  have hcR' : ∀ t, L (Function.update c k a) t ∈ StripEdgeRegion A a b := by
    intro t l
    rcases eq_or_ne l k with rfl | hl
    · simp [L, hk, hab]
    · simpa [L, hl] using hcR t l
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm
  have split : ∀ c' : Fin (n + 1) → ℝ, (∀ t, L c' t ∈ StripEdgeRegion A a b) →
      ∫ t, Φ (L c' t) = ∫ y : Fin n → ℝ, ∫ x : ℝ, Φ (L c' (Fin.insertNth k x y)) := by
    intro c' hc'
    have hI := integrable_line A a b M Φ hc hb c' hc'
    have hI2 := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hI
    rw [← mp.integral_comp' fun t => Φ (L c' t)]
    exact integral_prod_symm _ hI2
  rw [split c hcR, split _ hcR']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  set z₀ := L c (Fin.insertNth k 0 y) with hz0
  have e : ∀ c' : Fin (n + 1) → ℝ, (∀ l, l ≠ k → c' l = c l) → ∀ x : ℝ,
      L c' (Fin.insertNth k x y) = Function.update z₀ k ((c' k : ℂ) + x * I) := by
    intro c' hc' x
    funext l
    rcases Fin.eq_self_or_eq_succAbove k l with rfl | ⟨i, rfl⟩
    · simp [L]
    · simp [z₀, L, Fin.succAbove_ne, hc' _ (Fin.succAbove_ne k i)]
  have ls := line_shift (fun w => Φ (Function.update z₀ k w)) a b
    (M * ∏ i : Fin n, (1 + (z₀ (k.succAbove i)).im ^ 2)⁻¹) hab
    (hc.comp (by fun_prop) fun w hw => upd _ (hcR _) w hw.1 hw.2) (hd _ (hcR _) k hk)
    (fun w h1 h2 => by
      refine (hb _ (upd _ (hcR _) w h1 h2)).trans (le_of_eq ?_)
      simp only [integrableProductWeight, Fin.prod_univ_succAbove _ k, Function.update_self,
        Function.update_of_ne (Fin.succAbove_ne k _), z₀]
      ring)
  simp only [e c (fun _ _ => rfl), e (Function.update c k a) (fun l hl => by simp [hl]),
    Function.update_self, hck]
  exact ls

theorem move_all (A : Finset (Fin h)) (a b M : ℝ) (hab : a ≤ b) (Φ : (Fin h → ℂ) → ℂ)
    (hc : ContinuousOn Φ (StripEdgeRegion A a b)) (hb : ∀ z ∈ StripEdgeRegion A a b, ‖Φ z‖ ≤ M * integrableProductWeight z)
    (hd : ∀ z ∈ StripEdgeRegion A a b, ∀ k ∈ A,
      DifferentiableOn ℂ (fun w => Φ (Function.update z k w)) {w | a < w.re ∧ w.re < b}) :
    ∫ t, Φ (L (fun _ => b) t) = ∫ t, Φ (L (fun k => if k ∈ A then a else b) t) := by
  suffices hS : ∀ S ⊆ A, ∫ t, Φ (L (fun _ => b) t) =
      ∫ t, Φ (L (fun k => if k ∈ S then a else b) t) from hS A subset_rfl
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hkS ih =>
    intro hsub
    rw [Finset.insert_subset_iff] at hsub
    rw [ih hsub.2]
    cases h with
    | zero => exact k.elim0
    | succ n =>
      rw [move_one A a b M hab Φ hc hb hd _ ?_ k hsub.1 (by simp [hkS])]
      · congr 1
        funext t
        congr 2
        funext l
        rcases eq_or_ne l k with rfl | hl <;> simp [*]
      · intro t l
        by_cases hlS : l ∈ S
        · simp [L, hlS, hsub.2 hlS, hab]
        · by_cases hlA : l ∈ A <;> simp [L, hlS, hlA, hab]

def phi (η : Fin h → ℝ → ℂ) (e : Fin h → ℕ) (j : ℝ) (k : Fin h) (w : ℂ) : ℂ :=
  exp ((e k : ℂ) * w) * hat (η k) w * exp (j * w)

theorem phi_differentiable {r : ℕ} {η : Fin h → ℝ → ℂ} (hη : ∀ k, ArtinGalois.HankelTransformContinuation.Test h r 1 (η k))
    (e : Fin h → ℕ) (j : ℝ) (k : Fin h) : Differentiable ℂ (phi η e j k) := by
  have := hat_differentiable (hη k).1.continuous
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport _).trans (hη k).2.1))
  unfold phi
  fun_prop

theorem phi_bound {r : ℕ} {η : Fin h → ℝ → ℂ} (hη : ∀ k, ArtinGalois.HankelTransformContinuation.Test h r 1 (η k))
    {e : Fin h → ℕ} (he : ∀ k, e k ≤ h) (j : ℝ) {C : ℝ} (hC : C + 2 ≤ r) (k : Fin h) (w : ℂ)
    (h0 : 0 ≤ w.re) (h1 : w.re ≤ 1) :
    ‖phi η e j k w‖ * (1 + ‖w‖) ^ C ≤
      Real.exp h * LineShiftDecayConstant h r * Real.exp (j * w.re) * (1 + w.im ^ 2)⁻¹ := by
  have p : (0 : ℝ) < 1 + ‖w‖ := by positivity
  have pr : (0 : ℝ) < (1 + ‖w‖) ^ r := pow_pos p r
  have hh : ‖hat (η k) w‖ ≤ LineShiftDecayConstant h r / (1 + ‖w‖) ^ r :=
    (le_div_iff₀ pr).mpr (hat_decay (hη k) w h0 h1)
  have hq : (1 + ‖w‖) ^ C / (1 + ‖w‖) ^ r ≤ (1 + w.im ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub p]
    refine (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg w))
      (show C - r ≤ -((2 : ℕ) : ℝ) by push_cast; linarith)).trans ?_
    rw [Real.rpow_neg p.le, Real.rpow_natCast]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [Complex.sq_norm w, Complex.normSq_apply w, norm_nonneg w, sq_nonneg w.re]
  have hn : (e k : ℝ) * w.re ≤ h := by
    have : (e k : ℝ) ≤ h := by exact_mod_cast he k
    nlinarith [(Nat.cast_nonneg (e k) : (0 : ℝ) ≤ e k)]
  have hK := zero_le_Kd h r
  simp only [phi, norm_mul, Complex.norm_exp]
  calc _ ≤ Real.exp h * (LineShiftDecayConstant h r / (1 + ‖w‖) ^ r) * Real.exp (j * w.re) * (1 + ‖w‖) ^ C := by
        gcongr
        · simpa using hn
        · simp
    _ = Real.exp h * LineShiftDecayConstant h r * Real.exp (j * w.re) * ((1 + ‖w‖) ^ C / (1 + ‖w‖) ^ r) := by ring
    _ ≤ _ := by gcongr

def K1 (h r : ℕ) : ℝ := (Real.exp h * LineShiftDecayConstant h r) ^ h * Real.pi ^ h

theorem term_bound {r d : ℕ} {C a b Bd j : ℝ} (hC : C + 2 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) (hj : 0 ≤ j) (hBd : 0 ≤ Bd) (η : Fin h → ℝ → ℂ)
    (hη : ∀ k, ArtinGalois.HankelTransformContinuation.Test h r 1 (η k)) (A : Finset (Fin h)) (hA : h ≤ A.card + d)
    (G : (Fin h → ℂ) → ℂ) (hG : ContinuousOn G (StripEdgeRegion A a b))
    (hGb : ∀ z ∈ StripEdgeRegion A a b, ‖G z‖ ≤ Bd * ∏ k, (1 + ‖z k‖) ^ C)
    (hGd : ∀ z ∈ StripEdgeRegion A a b, ∀ k ∈ A,
      DifferentiableOn ℂ (fun w => G (Function.update z k w)) {w | a < w.re ∧ w.re < b})
    (e : Fin h → ℕ) (he : ∀ k, e k ≤ h) :
    Integrable (fun t => (∏ k, phi η e j k (L (fun _ => b) t k)) * G (L (fun _ => b) t)) ∧
    ‖∫ t, (∏ k, phi η e j k (L (fun _ => b) t k)) * G (L (fun _ => b) t)‖ ≤
      K1 h r * Bd * Real.exp (a * j * h + (b - a) * j * d) := by
  set Φ : (Fin h → ℂ) → ℂ := fun z => (∏ k, phi η e j k (z k)) * G z with hΦ
  have hp := phi_differentiable hη e j
  have hc : ContinuousOn Φ (StripEdgeRegion A a b) :=
    (continuous_finsetProd _ fun k _ => (hp k).continuous.comp (continuous_apply k)).continuousOn.mul hG
  set P := Real.exp h * LineShiftDecayConstant h r with hP
  have hP0 : 0 ≤ P := mul_nonneg (Real.exp_pos _).le (zero_le_Kd h r)
  have sharp : ∀ z ∈ StripEdgeRegion A a b,
      ‖Φ z‖ ≤ Bd * P ^ h * Real.exp (j * ∑ k, (z k).re) * integrableProductWeight z := by
    intro z hz
    have hre : ∀ k, a ≤ (z k).re ∧ (z k).re ≤ b := fun k => by
      have := hz k
      split_ifs at this
      · exact this
      · exact ⟨hab.trans_eq this.symm, this.le⟩
    calc ‖Φ z‖ ≤ (∏ k, ‖phi η e j k (z k)‖) * (Bd * ∏ k, (1 + ‖z k‖) ^ C) := by
          rw [hΦ, norm_mul, norm_prod]; gcongr; exact hGb z hz
      _ = Bd * ∏ k, ‖phi η e j k (z k)‖ * (1 + ‖z k‖) ^ C := by
          rw [Finset.prod_mul_distrib]; ring
      _ ≤ Bd * ∏ k, P * Real.exp (j * (z k).re) * (1 + (z k).im ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_) hBd
          exact phi_bound hη he j hC k (z k) (ha.trans (hre k).1) ((hre k).2.trans hb1)
      _ = _ := by
          simp only [integrableProductWeight, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Finset.mul_sum, Real.exp_sum]
          ring
  have hb : ∀ z ∈ StripEdgeRegion A a b, ‖Φ z‖ ≤ Bd * P ^ h * Real.exp (j * h) * integrableProductWeight z := by
    intro z hz
    refine (sharp z hz).trans ?_
    gcongr
    · unfold integrableProductWeight; positivity
    · calc ∑ k, (z k).re ≤ ∑ _k : Fin h, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
            have := hz k
            split_ifs at this <;> linarith [this]
        _ = h := by simp
  have hd : ∀ z ∈ StripEdgeRegion A a b, ∀ k ∈ A,
      DifferentiableOn ℂ (fun w => Φ (Function.update z k w)) {w | a < w.re ∧ w.re < b} := by
    intro z hz k hk
    refine DifferentiableOn.mul ?_ (hGd z hz k hk)
    refine DifferentiableOn.fun_finsetProd fun l _ => ?_
    rcases eq_or_ne l k with rfl | hl
    · simpa using (hp l).differentiableOn
    · simp [hl]
  refine ⟨integrable_line A a b _ Φ hc hb (fun _ => b) fun t k => ?_, ?_⟩
  · split_ifs <;> simp [L, hab]
  change ‖∫ t, Φ (L (fun _ => b) t)‖ ≤ _
  rw [move_all A a b _ hab Φ hc hb hd]
  set c := fun k => if k ∈ A then a else b with hcdef
  have hcR : ∀ t, L c t ∈ StripEdgeRegion A a b := fun t k => by
    by_cases hk : k ∈ A <;> simp [L, c, hk, hab]
  refine (norm_integral_le_of_norm_le (integrable_prod_inv_one_add_sq.const_mul (Bd * P ^ h *
    Real.exp (a * j * h + (b - a) * j * d))) (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · rw [← wgt_L_eq_prod_inv_one_add_sq c t]
    refine (sharp _ (hcR t)).trans ?_
    gcongr
    · unfold integrableProductWeight; positivity
    · have hs : ∑ k, (L c t k).re = (A.card : ℝ) * a + ((Aᶜ).card : ℝ) * b := by
        rw [← Finset.sum_add_sum_compl A]
        congr 1
        · rw [Finset.sum_congr rfl (g := fun _ => a) fun k hk => by simp [L, c, hk]]; simp
        · rw [Finset.sum_congr rfl (g := fun _ => b) fun k hk => by
            simp [L, c, Finset.mem_compl.mp hk]]
          simp
      have h2 : ((Aᶜ).card : ℝ) + A.card = h := by
        exact_mod_cast (Finset.card_compl_add_card A).trans (Fintype.card_fin h)
      have h3 : (h : ℝ) ≤ A.card + d := by exact_mod_cast hA
      rw [hs, eq_sub_of_add_eq h2]
      nlinarith [mul_nonneg (mul_nonneg hj (sub_nonneg.mpr hab)) (sub_nonneg.mpr h3)]
  · rw [integral_const_mul, integral_prod_inv_one_add_sq, K1, ← hP]; ring

end ArtinGaloisProofs.DeterminantLineShift
