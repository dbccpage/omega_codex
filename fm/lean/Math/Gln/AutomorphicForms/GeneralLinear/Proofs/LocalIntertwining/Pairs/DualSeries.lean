import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.LocalPairSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Rationality.Composition

open Filter Complex Polynomial
open scoped Classical Topology

namespace GeneralLinearForms.Proofs₂.LocalIntertwiningPairs
open GeneralLinearForms.Proofs₂.RationalityComposition (an dP dX)

variable {Q₀ : ℝ}

lemma sq (hq : 1 < Q₀) : ((√Q₀ : ℝ) : ℂ) = (Q₀ : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by linarith)]; norm_num

lemma qc (hq : 1 < Q₀) : (Q₀ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Q₀ ≠ 0)

lemma nrm (hq : 1 < Q₀) (z : ℂ) : ‖(Q₀ : ℂ) ^ z‖ = Q₀ ^ z.re := Complex.norm_cpow_eq_rpow_re_of_pos (by linarith) z

lemma Xeq (hq : 1 < Q₀) (ζ s : ℂ) : (ζ⁻¹ * (Q₀ : ℂ) ^ (-(s - 1 / 2)) * (√Q₀ : ℝ))⁻¹ = ζ * (Q₀ : ℂ) ^ (-(1 - s)) := by
  rw [sq hq, mul_assoc, ← cpow_add _ _ (qc hq), mul_inv, inv_inv, ← cpow_neg]; congr 2; ring

lemma mul_cpow_neg_sub_half_div_sqrt (hq : 1 < Q₀) (ζ s : ℂ) : ζ * (Q₀ : ℂ) ^ (-(s - 1 / 2)) / (√Q₀ : ℝ) = ζ * (Q₀ : ℂ) ^ (-s) := by
  rw [sq hq, mul_div_assoc, ← cpow_sub _ _ (qc hq)]; congr 2; ring

lemma small (hq : 1 < Q₀) {ρ : ℝ} (hρ : 0 < ρ) {t : ℝ} (h : 1 / 2 - Real.logb Q₀ ρ < t) : Q₀ ^ (-(t - 1 / 2)) < ρ :=
  (Real.lt_logb_iff_rpow_lt hq hρ).1 (by linarith)

lemma occ (hq : 1 < Q₀) (y : ℂ) (hy : y ≠ 0) : ∃ s : ℂ, (Q₀ : ℂ) ^ (-(s - 1 / 2)) = y := by
  have hl : ((Real.log Q₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  refine ⟨1 / 2 - Complex.log y / (Real.log Q₀ : ℝ), ?_⟩
  rw [cpow_def_of_ne_zero (qc hq), ← Complex.ofReal_log (by linarith)]
  have : ((Real.log Q₀ : ℝ) : ℂ) * -(1 / 2 - Complex.log y / (Real.log Q₀ : ℝ) - 1 / 2) = Complex.log y := by field_simp; ring
  rw [this, exp_log hy]

theorem dual (hq : 1 < Q₀) (ζ : ℂ) (hζ : ‖ζ‖ = 1) (Γ Γ' E₁ E₃ : ℂ → ℂ) (dE1 : Differentiable ℂ E₁) (dE3 : Differentiable ℂ E₃) (n1 : E₁ ≠ 0) (σ : ℝ)
    (C₁ C₃ C₄ C₆ K₀ : ℂ) (hC3 : C₃ ≠ 0) (hC4 : C₄ ≠ 0) (hC : C₁ * C₆ = K₀ ^ 2 * (C₃ * C₄))
    (R : ∀ s : ℂ, σ < s.re → C₁ * E₃ s = C₃ * Γ' (ζ * (Q₀ : ℂ) ^ (-(s - 1 / 2))) * E₁ s)
    (Lf : ∀ s : ℂ, σ < s.re → C₆ * E₁ (1 - s) = C₄ * Γ (ζ⁻¹ * (Q₀ : ℂ) ^ (-(s - 1 / 2))) * E₃ (1 - s))
    (PΓ QΓ : ℂ[X]) (ρ' : ℝ) (hρ' : 0 < ρ') (hrel : ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ' → QΓ.eval (x * (√Q₀ : ℝ))⁻¹ * Γ x = PΓ.eval (x * (√Q₀ : ℝ))⁻¹)
    (K' : ℕ) (ρ₂ : ℝ) (f' : ℂ → ℂ) (hρ₂ : 0 < ρ₂) (df' : DifferentiableOn ℂ f' (Metric.ball 0 ρ₂)) (hf' : ∀ x, x ≠ 0 → ‖x‖ < ρ₂ → f' x = x ^ K' * Γ' x) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ < ρ → Γ' x * PΓ.eval (x / (√Q₀ : ℝ)) = K₀ ^ 2 * QΓ.eval (x / (√Q₀ : ℝ)) := by
  have hq0 : (0 : ℝ) < Q₀ := by linarith
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ; exact zero_ne_one hζ
  have hζi : ‖ζ⁻¹‖ = 1 := by rw [norm_inv, hζ, inv_one]
  have S1 : ∀ u : ℂ, C₆ * QΓ.eval (ζ * (Q₀ : ℂ) ^ (-u)) * E₁ u = C₄ * PΓ.eval (ζ * (Q₀ : ℂ) ^ (-u)) * E₃ u := by
    have d1 : Differentiable ℂ fun u : ℂ => C₆ * QΓ.eval (ζ * (Q₀ : ℂ) ^ (-u)) * E₁ u := ((dP hq QΓ ζ).const_mul _).mul dE1
    have d2 : Differentiable ℂ fun u : ℂ => C₄ * PΓ.eval (ζ * (Q₀ : ℂ) ^ (-u)) * E₃ u := ((dP hq PΓ ζ).const_mul _).mul dE3
    set M : ℝ := max σ (1 / 2 - Real.logb Q₀ ρ') with hM
    have e := (an d1).eq_of_eventuallyEq (an d2) (z₀ := ((-M : ℝ) : ℂ)) (by
      have ho : IsOpen {u : ℂ | u.re < 1 - M} := isOpen_lt Complex.continuous_re continuous_const
      filter_upwards [ho.mem_nhds (show (((-M : ℝ) : ℂ)).re < 1 - M by simp)] with u hu
      have hu' : u.re < 1 - M := hu
      have h1 : σ < (1 - u).re := by
        have := le_max_left σ (1 / 2 - Real.logb Q₀ ρ'); simp only [sub_re, one_re]; linarith
      have h2 : 1 / 2 - Real.logb Q₀ ρ' < (1 - u).re := by
        have := le_max_right σ (1 / 2 - Real.logb Q₀ ρ'); simp only [sub_re, one_re]; linarith
      have hx0 : ζ⁻¹ * (Q₀ : ℂ) ^ (-((1 - u) - 1 / 2)) ≠ 0 := mul_ne_zero (inv_ne_zero hζ0) (by rw [Ne, cpow_eq_zero_iff]; exact fun h => qc hq h.1)
      have hxn : ‖ζ⁻¹ * (Q₀ : ℂ) ^ (-((1 - u) - 1 / 2))‖ < ρ' := by
        rw [norm_mul, hζi, one_mul, nrm hq]
        have := small hq hρ' h2
        convert this using 2
        simp
      have r := hrel _ hx0 hxn
      rw [Xeq hq, sub_sub_cancel] at r
      have l := Lf (1 - u) h1
      rw [sub_sub_cancel] at l
      show C₆ * QΓ.eval (ζ * (Q₀ : ℂ) ^ (-u)) * E₁ u = C₄ * PΓ.eval (ζ * (Q₀ : ℂ) ^ (-u)) * E₃ u
      rw [← r]
      linear_combination QΓ.eval (ζ * (Q₀ : ℂ) ^ (-u)) * l)
    exact fun u => congrFun e u
  have S2 : ∀ s : ℂ, σ < s.re → E₁ s ≠ 0 → Γ' (ζ * (Q₀ : ℂ) ^ (-(s - 1 / 2))) * PΓ.eval (ζ * (Q₀ : ℂ) ^ (-s)) = K₀ ^ 2 * QΓ.eval (ζ * (Q₀ : ℂ) ^ (-s)) := by
    intro s hs h1
    have a := S1 s
    have b := R s hs
    have : (C₃ * C₄ * E₁ s) * (Γ' (ζ * (Q₀ : ℂ) ^ (-(s - 1 / 2))) * PΓ.eval (ζ * (Q₀ : ℂ) ^ (-s)) - K₀ ^ 2 * QΓ.eval (ζ * (Q₀ : ℂ) ^ (-s))) = 0 := by
      linear_combination (-C₁) * a + C₄ * PΓ.eval (ζ * (Q₀ : ℂ) ^ (-s)) * (-b) + QΓ.eval (ζ * (Q₀ : ℂ) ^ (-s)) * E₁ s * hC
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hC3 hC4) h1)
    · exact sub_eq_zero.1 h
  refine ⟨min ρ₂ (Q₀ ^ (-(σ - 1 / 2))), lt_min hρ₂ (Real.rpow_pos_of_pos hq0 _), fun x hx hxn => ?_⟩
  obtain ⟨s₀, hs₀⟩ := occ hq (x / ζ) (div_ne_zero hx hζ0)
  have hxs : ζ * (Q₀ : ℂ) ^ (-(s₀ - 1 / 2)) = x := by rw [hs₀]; field_simp
  have hre : σ < s₀.re := by
    have h1 : ‖x‖ = Q₀ ^ (-(s₀.re - 1 / 2)) := by
      rw [← hxs, norm_mul, hζ, one_mul, nrm hq]; congr 1; simp
    have h2 := lt_of_lt_of_le hxn (min_le_right _ _)
    rw [h1, Real.rpow_lt_rpow_left_iff hq] at h2
    linarith
  set xs : ℂ → ℂ := fun s => ζ * (Q₀ : ℂ) ^ (-(s - 1 / 2)) with hxsd
  have cxs : Continuous xs := by
    have : Differentiable ℂ xs := ((dX hq).comp (differentiable_id.sub_const (1 / 2 : ℂ))).const_mul ζ
    exact this.continuous
  set G : ℂ → ℂ := fun s => f' (xs s) * PΓ.eval (xs s / (√Q₀ : ℝ)) - xs s ^ K' * (K₀ ^ 2 * QΓ.eval (xs s / (√Q₀ : ℝ))) with hG
  have hb : xs s₀ ∈ Metric.ball (0 : ℂ) ρ₂ := by
    rw [mem_ball_zero_iff]; show ‖ζ * (Q₀ : ℂ) ^ (-(s₀ - 1 / 2))‖ < ρ₂
    rw [hxs]; exact lt_of_lt_of_le hxn (min_le_left _ _)
  have cG : ContinuousAt G s₀ := by
    have c1 : ContinuousAt (fun s => f' (xs s)) s₀ :=
      ContinuousAt.comp (f := xs) (g := f') ((df'.differentiableAt (Metric.isOpen_ball.mem_nhds hb)).continuousAt) cxs.continuousAt
    have c2 : ∀ D : ℂ[X], Continuous fun s => D.eval (xs s / (√Q₀ : ℝ)) := fun D => D.continuous.comp (cxs.div_const _)
    exact (c1.mul (c2 PΓ).continuousAt).sub ((cxs.pow K').mul (continuous_const.mul (c2 QΓ))).continuousAt
  have ev : ∀ᶠ s in 𝓝[≠] s₀, G s = 0 := by
    have e1 : ∀ᶠ s in 𝓝[≠] s₀, E₁ s ≠ 0 := by
      rcases ((an dE1) s₀ (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exact absurd ((an dE1).eq_of_eventuallyEq (an (differentiable_const (0 : ℂ))) h) n1
      · exact h
    have e2 : ∀ᶠ s in 𝓝[≠] s₀, σ < s.re ∧ xs s ∈ Metric.ball (0 : ℂ) ρ₂ :=
      nhdsWithin_le_nhds (Filter.Eventually.and (p := fun s : ℂ => σ < s.re) (q := fun s => xs s ∈ Metric.ball (0 : ℂ) ρ₂)
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre) (cxs.continuousAt (Metric.isOpen_ball.mem_nhds hb)))
    filter_upwards [e1, e2] with s h1 h2
    have hx0 : xs s ≠ 0 := mul_ne_zero hζ0 (by rw [Ne, cpow_eq_zero_iff]; exact fun h => qc hq h.1)
    have k := S2 s h2.1 h1
    have k2 : xs s / (√Q₀ : ℝ) = ζ * (Q₀ : ℂ) ^ (-s) := mul_cpow_neg_sub_half_div_sqrt hq ζ s
    have k3 : Γ' (xs s) * PΓ.eval (ζ * (Q₀ : ℂ) ^ (-s)) = K₀ ^ 2 * QΓ.eval (ζ * (Q₀ : ℂ) ^ (-s)) := k
    show f' (xs s) * PΓ.eval (xs s / (√Q₀ : ℝ)) - xs s ^ K' * (K₀ ^ 2 * QΓ.eval (xs s / (√Q₀ : ℝ))) = 0
    rw [hf' _ hx0 (mem_ball_zero_iff.1 h2.2), k2]
    linear_combination xs s ^ K' * k3
  have g0 : G s₀ = 0 :=
    tendsto_nhds_unique (cG.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (ev.mono fun s h => h.symm))
  have : xs s₀ = x := hxs
  rw [hG] at g0
  simp only [this] at g0
  rw [hf' x hx (lt_of_lt_of_le hxn (min_le_left _ _))] at g0
  have h3 : x ^ K' * (Γ' x * PΓ.eval (x / (√Q₀ : ℝ)) - K₀ ^ 2 * QΓ.eval (x / (√Q₀ : ℝ))) = 0 := by linear_combination g0
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h (pow_ne_zero _ hx)
  · exact sub_eq_zero.1 h

end GeneralLinearForms.Proofs₂.LocalIntertwiningPairs
