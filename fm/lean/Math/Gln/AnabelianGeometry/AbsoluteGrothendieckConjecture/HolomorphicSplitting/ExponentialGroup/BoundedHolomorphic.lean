import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.Statement

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.ExponentialGroup
open NormedSpace
noncomputable section
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E]

theorem norm_pow_le_norm_one_mul (x : E) (n : ℕ) : ‖x ^ n‖ ≤ ‖(1 : E)‖ * ‖x‖ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem boundedHolomorphic_mono {U V : Set ℂ} {f : ℂ → E} (h : IsBoundedHolomorphicOn U f) (hV : V ⊆ U) : IsBoundedHolomorphicOn V f :=
  ⟨h.1.mono hV, h.2.imp fun _ hC u hu => hC u (hV hu)⟩

theorem boundedHolomorphic_congr {U : Set ℂ} {f g : ℂ → E} (h : IsBoundedHolomorphicOn U f) (hg : ∀ u ∈ U, g u = f u) : IsBoundedHolomorphicOn U g :=
  ⟨h.1.congr hg, h.2.imp fun _ hC u hu => (hg u hu).symm ▸ hC u hu⟩

theorem boundedHolomorphic_const (U : Set ℂ) (a : E) : IsBoundedHolomorphicOn U fun _ : ℂ => a :=
  ⟨differentiableOn_const a, ‖a‖, fun _ _ => le_rfl⟩

theorem boundedHolomorphic_add {U : Set ℂ} {f g : ℂ → E} (hf : IsBoundedHolomorphicOn U f) (hg : IsBoundedHolomorphicOn U g) :
    IsBoundedHolomorphicOn U fun u : ℂ => f u + g u := by
  obtain ⟨h1, C, hC⟩ := hf
  obtain ⟨h2, D, hD⟩ := hg
  exact ⟨h1.add h2, C + D, fun u hu => (norm_add_le _ _).trans (add_le_add (hC u hu) (hD u hu))⟩

theorem boundedHolomorphic_neg {U : Set ℂ} {f : ℂ → E} (hf : IsBoundedHolomorphicOn U f) : IsBoundedHolomorphicOn U fun u : ℂ => -f u := by
  obtain ⟨h1, C, hC⟩ := hf
  exact ⟨h1.neg, C, fun u hu => by rw [norm_neg]; exact hC u hu⟩

theorem boundedHolomorphic_sub {U : Set ℂ} {f g : ℂ → E} (hf : IsBoundedHolomorphicOn U f) (hg : IsBoundedHolomorphicOn U g) :
    IsBoundedHolomorphicOn U fun u : ℂ => f u - g u :=
  boundedHolomorphic_congr (boundedHolomorphic_add hf (boundedHolomorphic_neg hg)) fun _ _ => sub_eq_add_neg _ _

theorem boundedHolomorphic_mul {U : Set ℂ} {f g : ℂ → E} (hf : IsBoundedHolomorphicOn U f) (hg : IsBoundedHolomorphicOn U g) :
    IsBoundedHolomorphicOn U fun u : ℂ => f u * g u := by
  obtain ⟨h1, C, hC⟩ := hf
  obtain ⟨h2, D, hD⟩ := hg
  exact ⟨h1.mul h2, C * D, fun u hu => (norm_mul_le _ _).trans
    (mul_le_mul (hC u hu) (hD u hu) (norm_nonneg _) ((norm_nonneg _).trans (hC u hu)))⟩

theorem boundedHolomorphic_smul {U : Set ℂ} {f : ℂ → E} (c : ℂ) (hf : IsBoundedHolomorphicOn U f) : IsBoundedHolomorphicOn U fun u : ℂ => c • f u := by
  obtain ⟨h1, C, hC⟩ := hf
  exact ⟨h1.const_smul c, ‖c‖ * C, fun u hu => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC u hu) (norm_nonneg _)⟩

variable [CompleteSpace E]

theorem norm_exp_le_norm_one_mul_exp (x : E) : ‖exp x‖ ≤ ‖(1 : E)‖ * Real.exp ‖x‖ := by
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • x ^ n) (exp x) := exp_series_hasSum_exp' x
  have h2 : HasSum (fun n : ℕ => ‖x‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp ‖x‖
  refine h1.norm_le_of_bounded (h2.mul_left ‖(1 : E)‖) fun n => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, mul_comm, ← div_eq_mul_inv, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (norm_pow_le_norm_one_mul x n) (Nat.cast_nonneg _)

theorem differentiable_exp_banachAlgebra : Differentiable ℂ (exp : E → E) :=
  fun x => (exp_analytic (𝕂 := ℂ) x).differentiableAt

theorem differentiableOn_exp {U : Set ℂ} {f : ℂ → E} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun u : ℂ => exp (f u)) U :=
  differentiable_exp_banachAlgebra.comp_differentiableOn hf

theorem boundedHolomorphic_exp {U : Set ℂ} {f : ℂ → E} (hf : IsBoundedHolomorphicOn U f) : IsBoundedHolomorphicOn U fun u : ℂ => exp (f u) := by
  obtain ⟨h1, C, hC⟩ := hf
  exact ⟨differentiableOn_exp h1, ‖(1 : E)‖ * Real.exp C, fun u hu => (norm_exp_le_norm_one_mul_exp _).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hC u hu)) (norm_nonneg _))⟩

theorem exp_add_of_commute_banachAlgebra {x y : E} (h : Commute x y) : exp (x + y) = exp x * exp y :=
  letI : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  exp_add_of_commute h

theorem exp_neg_mul_exp_banachAlgebra (x : E) : exp (-x) * exp x = 1 := by
  rw [← exp_add_of_commute_banachAlgebra (Commute.refl x).neg_left, neg_add_cancel, exp_zero]

theorem exp_mul_exp_neg_banachAlgebra (x : E) : exp x * exp (-x) = 1 := by
  rw [← exp_add_of_commute_banachAlgebra (Commute.refl x).neg_right, add_neg_cancel, exp_zero]

theorem isUnit_exp_banachAlgebra (x : E) : IsUnit (exp x) :=
  ⟨⟨exp x, exp (-x), exp_mul_exp_neg_banachAlgebra x, exp_neg_mul_exp_banachAlgebra x⟩, rfl⟩

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.ExponentialGroup
