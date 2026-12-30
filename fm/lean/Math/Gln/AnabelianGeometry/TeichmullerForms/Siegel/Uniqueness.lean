import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Transformation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Theta

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

namespace Theta
variable {τ : Matrix n n ℂ}

theorem eq_zero_of_support (hτ : τ ∈ upperHalfSpace n) {t : n ⊕ n → ℚ_[p]}
    (h : ∀ y, theta τ y ≠ 0 → stdChar p (pairing t y) = 1) : t = 0 := by
  have H := hasSum_norm_theta_sq (p := p) hτ 1
  have h₀ := (meanSquare_pos hτ).ne'
  obtain ⟨m, hm, hw⟩ := exists_eq_of_hasSum (x := fun m : n ⊕ n → ℤ => Int.cast ∘ m + t)
    (a := fun m => (meanSquare τ * signedWeight τ m : ℝ)) (fun y => by
      convert (H y).mul_right (stdChar p (pairing t y)) using 1
      · simp [pairing_add_left, AddChar.map_add_eq_mul, mul_assoc]
      · by_cases hy : theta τ y = 0 <;> simp [hy, h y])
    H ((add_left_injective t).comp Int.cast_injective.comp_left) Int.cast_injective.comp_left 0 (by simpa)
  have hw : signedWeight τ m = 1 := by simpa [h₀] using hw
  obtain rfl : m = 0 := by
    by_contra hm
    refine (isPositive_of_posDef (posDef_metric hτ) (Int.cast ∘ m) (by simpa [funext_iff] using hm)).ne' ?_
    exact (lengthSq_eq_log m).trans (by simp [hw])
  simpa using hm.symm

theorem theta_add_two_smul (τ : Matrix n n ℂ) (y : n ⊕ n → ℚ_[p]) (m : n ⊕ n → ℤ) :
    theta τ (y + (2 : ℚ_[p]) • Int.cast ∘ m) = stdChar p (pairing y (Int.cast ∘ m)) * theta τ y := by
  rw [theta_add_integral τ y (by convert norm_intCast_le (p := p) (2 • m); ext; simp)]
  refine congrArg (· * _) (stdChar_congr ?_)
  convert Padic.norm_int_le_one (p := p) (2 * splitForm m) using 2
  rw [splitForm_smul]
  simp [pairing_eq_dotProduct, splitForm]
  ring

end Theta

variable (p n) in
theorem uniqueness : Uniqueness p n := by
  intro τ hτ τ' hτ' w κ hw h
  have h₀ := (meanSquare_pos hτ').ne'
  have inj : Function.Injective fun m : n ⊕ n → ℤ => (Int.cast ∘ m : _ → ℚ_[p]) := Int.cast_injective.comp_left
  have hw : Function.Injective (adjoint w).mulVec := mulVec_injective_of_isUnit <|
    (isUnit_iff_isUnit_det _).2 (by simp [adjoint, det_neg, hw, (isUnit_det_J n ℚ_[p]).ne_zero])
  choose f hf hc using fun m => exists_eq_of_hasSum (a := fun m => (meanSquare τ' * signedWeight τ' m : ℝ))
    (fun y => by simpa [pairing_adjoint, h] using hasSum_norm_theta_sq hτ' 1 (w *ᵥ y))
    (hasSum_norm_theta_sq hτ κ) (hw.comp inj) inj m (by simp [h₀, signedWeight_ne_zero])
  obtain ⟨γ, rfl⟩ : ∃ γ : Matrix _ _ ℤ, w = γ.map Int.cast := by
    refine ⟨adjoint (of fun i j => f (Pi.single j 1) i), (adjoint_adjoint w).symm.trans
      (.trans (congrArg _ ?_) (adjoint_map (Int.castRingHom ℚ_[p]) _))⟩
    ext i j
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hf (Pi.single j 1)) i).symm
  have hadj (m) : (Int.cast ∘ (adjoint γ *ᵥ m) : _ → ℚ_[p]) = adjoint (γ.map Int.cast) *ᵥ (Int.cast ∘ m) := by
    rw [intCast_comp_mulVec]
    exact congrArg (· *ᵥ _) (adjoint_map (Int.castRingHom ℚ_[p]) γ).symm
  obtain rfl : f = (adjoint γ).mulVec := funext fun m => inj ((hf m).trans (hadj m).symm)
  simp only [Complex.ofReal_inj] at hc
  have hκ : ‖κ‖ ^ 2 * meanSquare τ = meanSquare τ' := by simpa using hc 0
  have hκ₀ : κ ≠ 0 := by rintro rfl; simp [h₀.symm] at hκ
  have hinv (m) : adjoint γ *ᵥ γ *ᵥ m = m := by
    refine inj (sub_eq_zero.1 (eq_zero_of_support hτ fun y hy => ?_))
    have := h (y + (2 : ℚ_[p]) • Int.cast ∘ m)
    rw [mulVec_add, mulVec_smul, ← intCast_comp_mulVec, theta_add_two_smul, theta_add_two_smul, h,
      mul_left_comm κ, mul_left_inj' (mul_ne_zero hκ₀ hy)] at this
    dsimp only
    rw [pairing_sub_left, hadj, pairing_adjoint, pairing_swap, pairing_swap _ y, neg_sub_neg,
      AddChar.map_sub_eq_div, this, div_self (stdChar_ne_zero _)]
  have hs (m) : signedWeight τ' (γ *ᵥ m) = signedWeight τ m := by
    simpa only [hκ, hinv, mul_right_inj' h₀] using (hc (γ *ᵥ m)).symm
  have hγ : IsSimilitude 1 γ := ⟨fun y z => by rw [← pairing_adjoint, hinv]; simp, fun m => by
    simpa using two_dvd_of_signedWeight (τ := τ) (τ' := τ') (m := m) (m' := γ *ᵥ m)
      (by simp [hs, signedWeight_ne_zero])⟩
  refine ⟨γ, hγ, rfl, eq_of_lengthSq hτ' (moebius_mem (mem_symplecticGroup hγ) hτ) fun m => ?_⟩
  obtain ⟨m, rfl⟩ := mulVec_surjective_iff_isUnit.2 hγ.isUnit m
  rw [lengthSq_eq_log, hs, ← lengthSq_eq_log, intCast_comp_mulVec, lengthSq_moebius (mem_symplecticGroup hγ) hτ]

end MainClauses.AnabelianReciprocity.Forms.Siegel
