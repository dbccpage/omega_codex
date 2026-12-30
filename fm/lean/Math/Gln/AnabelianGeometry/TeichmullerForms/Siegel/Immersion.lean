import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Means

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology Theta

variable (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n]

theorem immersion : Immersion p n := by
  intro τ hτ Δ s hΔ h
  let Q (σ : Matrix n n ℂ) (m : n → ℤ) : ℂ := (fun i => (m i : ℂ)) ⬝ᵥ σ *ᵥ fun i => (m i : ℂ)
  let x (m : n → ℤ) : n ⊕ n → ℚ_[p] := Sum.elim 0 fun i => -m i
  have hθ (σ) (y : n ⊕ n → ℚ_[p]) :
      theta σ (Sum.elim (y ∘ .inl) 0) = ∑' m, e (Q σ m / 2) * stdChar p (pairing (x m) y) := by
    simp [theta_eq_tsum σ (Sum.elim (y ∘ .inl) 0) 0 (by simp) (by simp), Q, x, pairing]
  obtain ⟨u, hu, H⟩ := (isPositive_of_posDef hτ.2).exists_majorant 0
  obtain ⟨U, hU, hopen, h₀⟩ := eventually_nhds_iff.1 ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)
    (f := fun t : ℂ => ((τ + t • Δ).map Complex.im, (0 : n → ℝ)))).eventually H)
  have hd (m t) : HasDerivAt (fun t : ℂ => e (Q (τ + t • Δ) m / 2))
      (e (Q (τ + t • Δ) m / 2) * (2 * Real.pi * Complex.I * (Q Δ m / 2))) t := by
    simp only [Q, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    exact ((((hasDerivAt_mul_const _).const_add _).div_const 2).const_mul _).cexp
  have key (y) : HasSum (fun m =>
      e (Q τ m / 2) * (Real.pi * Complex.I * Q Δ m - s) * stdChar p (pairing (x m) y)) 0 := by
    have hb (m t) (ht : t ∈ U) : ‖e (Q (τ + t • Δ) m / 2) * stdChar p (pairing (x m) y)‖ ≤ u m := by
      simpa [← norm_e_quadratic, Q] using hU t ht m
    have := (Complex.hasSum_deriv_of_summable_norm hu
      (fun m t _ => ((hd m t).mul_const _).differentiableAt.differentiableWithinAt) hopen hb h₀).sub
      ((hu.of_norm_bounded (hb · 0 h₀)).hasSum.mul_left s)
    simp only [← hθ, h, ((hd _ _).mul_const _).deriv, zero_smul, add_zero, sub_self] at this
    exact this.congr_fun fun m => by ring
  have hs (m) : Real.pi * Complex.I * Q Δ m = s := by
    simpa [ballCoeff, ballMean, Theta.e_ne_zero, sub_eq_zero] using
      tendsto_ballCoeff_apply key (fun a b hab => funext fun i => by simpa [x] using congrFun hab (.inr i)) m
  have hQ (m) : Q Δ m = 0 := by simpa [Q] using (hs m).trans (hs 0).symm
  have hdiag (i) : Δ i i = 0 := by simpa [Q, dotProduct, mulVec, Pi.single_apply] using hQ (Pi.single i 1)
  ext i j
  simpa [Q, dotProduct, mulVec, mul_add, add_mul, Finset.sum_add_distrib, hdiag, hΔ.apply i j] using
    hQ fun k => (if k = i then 1 else 0) + if k = j then 1 else 0

end MainClauses.AnabelianReciprocity.Forms.Siegel
