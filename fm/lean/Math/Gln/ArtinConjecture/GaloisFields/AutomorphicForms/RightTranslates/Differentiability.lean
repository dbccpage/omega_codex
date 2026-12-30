import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter Topology Asymptotics
noncomputable section
namespace ArtinGaloisProofs.RightTranslatePreservesGood
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {r : ℕ}

def U (X : Matrix (Fin r) (Fin r) ℂ) (t : ℝ) : GL (Fin r) ℂ := (Matrix.isUnit_exp ((t : ℂ) • X)).unit

theorem smul_eq (X : Matrix (Fin r) (Fin r) ℂ) (t : ℝ) : ((t : ℂ) • X) = t • X := by
  ext i j; simp [Complex.real_smul]

theorem U_val (X : Matrix (Fin r) (Fin r) ℂ) (t : ℝ) :
    ((U X t : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = NormedSpace.exp (t • X) := by
  rw [U, IsUnit.unit_spec, smul_eq]

theorem U_zero (X : Matrix (Fin r) (Fin r) ℂ) : U X 0 = 1 := by
  ext1; rw [U_val, zero_smul, NormedSpace.exp_zero, Units.val_one]

theorem U_add (X : Matrix (Fin r) (Fin r) ℂ) (s t : ℝ) : U X (s + t) = U X s * U X t := by
  ext1
  rw [Units.val_mul, U_val, U_val, U_val, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)

theorem U_neg (X : Matrix (Fin r) (Fin r) ℂ) (t : ℝ) : U X (-t) = (U X t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← U_add, neg_add_cancel, U_zero])

theorem U_val_cont (X : Matrix (Fin r) (Fin r) ℂ) :
    Continuous fun t : ℝ => ((U X t : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
  simp only [U_val]
  exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).continuousAt

theorem U_cont (X : Matrix (Fin r) (Fin r) ℂ) : Continuous (U X) := by
  refine Units.continuous_iff.2 ⟨U_val_cont X, ?_⟩
  have : (fun t : ℝ => (((U X t)⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) =
      fun t => ((U X (-t) : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
    funext t; rw [U_neg]
  rw [this]
  exact (U_val_cont X).comp continuous_neg

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : Type}

def P (X : β → Matrix (Fin r) (Fin r) ℂ) (κ : β → E →L[ℝ] ℝ) : List β → E → GL (Fin r) ℂ
  | [], _ => 1
  | b :: l, z => P X κ l z * U (X b) (κ b z)

theorem P_zero (X : β → Matrix (Fin r) (Fin r) ℂ) (κ : β → E →L[ℝ] ℝ) (l : List β) : P X κ l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [P, ih, map_zero, U_zero, one_mul]

theorem P_cont (X : β → Matrix (Fin r) (Fin r) ℂ) (κ : β → E →L[ℝ] ℝ) (l : List β) : Continuous (P X κ l) := by
  induction l with
  | nil => exact continuous_const
  | cons b l ih => exact ih.mul ((U_cont (X b)).comp (κ b).continuous)

theorem shift_deriv (φ : GL (Fin r) ℂ → ℂ) (D : GL (Fin r) ℂ → ℂ) (X : Matrix (Fin r) (Fin r) ℂ)
    (hD : ∀ M, HasDerivAt (fun t => φ (M * U X t)) (D M) 0) (N : GL (Fin r) ℂ) (τ : ℝ) :
    HasDerivAt (fun t => φ (N * U X t)) (D (N * U X τ)) τ := by
  have h := hD (N * U X τ)
  rw [← sub_self τ] at h
  have h2 := HasDerivAt.scomp (g₁ := fun t : ℝ => φ (N * U X τ * U X t)) (h := fun x : ℝ => x - τ) τ h
    ((hasDerivAt_id' τ).sub_const τ)
  rw [one_smul] at h2
  have e : ((fun t : ℝ => φ (N * U X τ * U X t)) ∘ fun x : ℝ => x - τ) = fun t => φ (N * U X t) := by
    funext x
    simp only [Function.comp]
    rw [mul_assoc, ← U_add, add_sub_cancel]
  rw [e] at h2; exact h2

theorem core (X : β → Matrix (Fin r) (Fin r) ℂ) (κ : β → E →L[ℝ] ℝ) (φ : GL (Fin r) ℂ → ℂ) (D : β → GL (Fin r) ℂ → ℂ)
    (hD : ∀ b M, HasDerivAt (fun t => φ (M * U (X b) t)) (D b M) 0) (hC : ∀ b, Continuous (D b))
    (l : List β) (M : GL (Fin r) ℂ) :
    HasFDerivAt (fun z => φ (M * P X κ l z)) ((l.map fun b => (κ b).smulRight (D b M)).sum) 0 := by
  induction l with
  | nil =>
    simp only [P, mul_one, List.map_nil, List.sum_nil]
    exact hasFDerivAt_const _ _
  | cons b l ih =>
    have key : HasFDerivAt (fun z => φ (M * P X κ l z * U (X b) (κ b z)) - φ (M * P X κ l z))
        ((κ b).smulRight (D b M)) 0 := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      set c := ‖κ b‖ + 1 with hcdef
      have hc : 0 < c := by positivity
      have hΨ : Continuous (fun p : E × ℝ => M * P X κ l p.1 * U (X b) p.2) :=
        (continuous_const.mul ((P_cont X κ l).comp continuous_fst)).mul ((U_cont (X b)).comp continuous_snd)
      have hcont : ContinuousAt (fun p : E × ℝ => D b (M * P X κ l p.1 * U (X b) p.2)) (0, 0) :=
        ((hC b).comp hΨ).continuousAt
      have h00 : M * P X κ l (0 : E) * U (X b) 0 = M := by rw [P_zero, U_zero, mul_one, mul_one]
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hcont (ε / c) (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < δ / c by positivity)] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hzδ : ‖z‖ < δ := lt_of_lt_of_le hz (div_le_self hδ.le (by rw [hcdef]; linarith [norm_nonneg (κ b)]))
      have hκ : ‖κ b z‖ ≤ c * ‖z‖ :=
        ((κ b).le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
      have hκδ : ‖κ b z‖ < δ := by
        calc ‖κ b z‖ ≤ c * ‖z‖ := hκ
          _ < c * (δ / c) := mul_lt_mul_of_pos_left hz hc
          _ = δ := by field_simp
      set N := M * P X κ l z
      let h : ℝ → ℂ := fun τ => φ (N * U (X b) τ) - (τ : ℂ) * D b M
      have hder : ∀ τ ∈ Set.uIcc 0 (κ b z), HasDerivWithinAt h (D b (N * U (X b) τ) - D b M) (Set.uIcc 0 (κ b z)) τ := by
        intro τ _
        have h1 := shift_deriv φ (D b) (X b) (hD b) N τ
        have h2 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * D b M) (D b M) τ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const (D b M)
        exact (h1.sub h2).hasDerivWithinAt
      have hbd : ∀ τ ∈ Set.uIcc 0 (κ b z), ‖D b (N * U (X b) τ) - D b M‖ ≤ ε / c := by
        intro τ hτ
        have hτ' : |τ| ≤ |κ b z| := by
          rcases le_total 0 (κ b z) with h0 | h0
          · rw [Set.uIcc_of_le h0] at hτ
            rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
          · rw [Set.uIcc_of_ge h0] at hτ
            rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1]
        have hp : dist (z, τ) ((0 : E), (0 : ℝ)) < δ := by
          rw [Prod.dist_eq, dist_zero_right, Real.dist_eq, sub_zero]
          exact max_lt hzδ (lt_of_le_of_lt hτ' (by simpa [Real.norm_eq_abs] using hκδ))
        have := hδ' hp
        simp only [h00] at this
        rw [dist_eq_norm] at this
        exact this.le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_uIcc _ _)
        Set.left_mem_uIcc Set.right_mem_uIcc
      have e1 : h (κ b z) - h 0 = (φ (M * P X κ l z * U (X b) (κ b z)) - φ (M * P X κ l z)) - (κ b z : ℂ) * D b M := by
        simp only [h, N, U_zero, mul_one, Complex.ofReal_zero, zero_mul, sub_zero]; ring
      simp only [zero_add, map_zero, P_zero, U_zero, mul_one, sub_self, sub_zero, ContinuousLinearMap.smulRight_apply,
        Complex.real_smul]
      rw [← e1]
      calc ‖h (κ b z) - h 0‖ ≤ ε / c * ‖κ b z - 0‖ := hmvt
        _ ≤ ε / c * (c * ‖z‖) := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hκ (by positivity)
        _ = ε * ‖z‖ := by field_simp
    have hsum := ih.add key
    have e : (fun z => φ (M * P X κ (b :: l) z)) = (fun z => φ (M * P X κ l z)) +
        fun z => φ (M * P X κ l z * U (X b) (κ b z)) - φ (M * P X κ l z) := by
      funext z
      simp only [P, Pi.add_apply]
      rw [← mul_assoc]; ring
    have e2 : (List.map (fun b => (κ b).smulRight (D b M)) (b :: l)).sum =
        (List.map (fun b => (κ b).smulRight (D b M)) l).sum + (κ b).smulRight (D b M) := by
      rw [List.map_cons, List.sum_cons, add_comm]
    rw [e, e2]; exact hsum

end ArtinGaloisProofs.RightTranslatePreservesGood
