import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SeriesRationality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaPolynomialGluing

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem mul_ne {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (f0 : f ≠ 0) (g0 : g ≠ 0) : (fun s => f s * g s) ≠ 0 := by
  intro h
  have := AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (U := Set.univ) (hf.differentiableOn.analyticOnNhd isOpen_univ)
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (fun z _ => congrFun h z) isPreconnected_univ
  rcases this with h | h
  · exact f0 (funext fun z => h z (Set.mem_univ z))
  · exact g0 (funext fun z => h z (Set.mem_univ z))

theorem xeq (Q : ℝ) (hQ : 1 < Q) (ζ s : ℂ) (_hζ : ζ ≠ 0) :
    (ζ⁻¹ * (Q : ℂ) ^ (-((1 - s) - 1 / 2)) * ((√Q : ℝ) : ℂ))⁻¹ = ζ * (Q : ℂ) ^ (-s) := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ0.ne'
  have hs : ((√Q : ℝ) : ℂ) = (Q : ℂ) ^ ((1 / 2 : ℂ)) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hQ0.le]; norm_num
  rw [hs, mul_assoc, ← Complex.cpow_add _ _ hQc]
  have : -((1 - s) - 1 / 2) + 1 / 2 = s := by ring
  rw [this, mul_inv, inv_inv, Complex.cpow_neg]

theorem main : GeneralLinearForms.GammaMultiplicativity.St_gl := by
  intro k _ _ v S' a' e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ Pg Qg A B Z c b σ' PΓ QΓ ρ hEv hGJ hζ hE1 hE2 hρ hΓ
  obtain ⟨dE1, dE2, dE3, dop, dj, dj', hop, C₁, C₂, C₃, C₄, C₅, C₆, hC1, hC2, hC3, hC4, hC5, hC6, hev⟩ := hEv
  obtain ⟨dZ, hZ, hc, hgj⟩ := hGJ
  have hq := q_gt v
  have hq0 : (0 : ℝ) < q v := by linarith
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at hζ; exact zero_ne_one hζ
  refine ⟨max (max σ σ') (1 / 2 - Real.logb (q v) ρ), E₁, E₂, fun s => op s * Z s, j', C₁, C₂, C₄ / c * exp (-b), C₅ / c * exp (-b), 0, 0, b, b,
    dE1, dE2, dop.mul dZ, dj.comp ((differentiable_const 1).sub differentiable_id), dj', hE1, hE2, mul_ne dop dZ hop hZ, hC1, hC2,
    mul_ne_zero (div_ne_zero hC4 hc) (exp_ne_zero _), mul_ne_zero (div_ne_zero hC5 hc) (exp_ne_zero _), ?_, ?_⟩
  · intro s hs
    have h1 : σ < s.re := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hs
    have h2 : σ' < s.re := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hs
    obtain ⟨L, L', hL, hL', g1, g2⟩ := hgj s h2
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hev s h1 L L' hL hL'
    simp only [qs] at g1
    refine ⟨?_, ?_, ?_⟩
    · simp only [zero_mul, exp_zero, mul_one]
      rw [e1]; linear_combination (-(C₁ * op s * bR s)) * g1
    · simp only [zero_mul, exp_zero, mul_one]
      rw [e2]; linear_combination (-(C₂ * j' s * op s * bR s)) * g1
    · intro _ hU hQ hA
      rw [hA, mul_zero, zero_mul] at g1
      rcases mul_eq_zero.mp g1 with h | h
      · exact hQ h
      · exact hU (by simp [h])
  · intro s hs
    set M := max (max σ σ') (1 / 2 - Real.logb (q v) ρ) with hM
    have hs' : M + 1 < (1 - s).re := by
      simp only [sub_re, one_re]; linarith
    have h1 : σ < (1 - s).re := by
      have : σ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have h2 : σ' < (1 - s).re := by
      have : σ' ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have h3 : 1 / 2 - Real.logb (q v) ρ ≤ M := le_max_right _ _
    obtain ⟨L, L', hL, hL', g1, g2⟩ := hgj (1 - s) h2
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hev (1 - s) h1 L L' hL hL'
    have hss : 1 - (1 - s) = s := by ring
    rw [hss] at g2 e4 e5
    set x : ℂ := ζ⁻¹ * (q v : ℂ) ^ (-((1 - s) - 1 / 2)) with hx
    have hx0 : x ≠ 0 := by
      refine mul_ne_zero (inv_ne_zero hζ0) ?_
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne')]
      exact exp_ne_zero _
    have hxn : ‖x‖ < ρ := by
      rw [hx, norm_mul, norm_inv, hζ, inv_one, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
      have hr : (q v) ^ Real.logb (q v) ρ = ρ := Real.rpow_logb hq0 hq.ne' hρ
      rw [← hr]
      apply Real.rpow_lt_rpow_of_exponent_lt hq
      simp only [neg_re, sub_re, one_re, div_ofNat_re] at hs' ⊢
      linarith
    have hG := hΓ x hx0 hxn
    rw [hx, xeq (q v) hq ζ s hζ0, ← hx] at hG
    have hexp : exp (-b) * exp (b * s) * exp (b * (1 - s)) = 1 := by
      rw [← exp_add, ← exp_add]
      have : -b + b * s + b * (1 - s) = 0 := by ring
      rw [this, exp_zero]
    refine ⟨?_, ?_, ?_⟩
    · show E₁ s * _ * B (1 - s) = _ * _ * (op s * Z s) * _ * j (1 - s) * bL (1 - s)
      rw [e4, g2]
      have : C₄ / c * exp (-b) * exp (b * s) * (op s * (c * exp (b * (1 - s)) * B (1 - s) * L')) * eval (ζ * (q v : ℂ) ^ (-s)) PΓ * j (1 - s) * bL (1 - s)
          = C₄ * (exp (-b) * exp (b * s) * exp (b * (1 - s))) * (op s * (B (1 - s) * L')) * eval (ζ * (q v : ℂ) ^ (-s)) PΓ * j (1 - s) * bL (1 - s) := by
        field_simp
      rw [this, hexp, ← hG]; ring
    · show E₂ s * _ * B (1 - s) = _ * _ * (op s * Z s) * _ * bL (1 - s)
      rw [e5, g2]
      have : C₅ / c * exp (-b) * exp (b * s) * (op s * (c * exp (b * (1 - s)) * B (1 - s) * L')) * eval (ζ * (q v : ℂ) ^ (-s)) PΓ * bL (1 - s)
          = C₅ * (exp (-b) * exp (b * s) * exp (b * (1 - s))) * (op s * (B (1 - s) * L')) * eval (ζ * (q v : ℂ) ^ (-s)) PΓ * bL (1 - s) := by
        field_simp
      rw [this, hexp, ← hG]; ring
    · intro hU hB
      apply hU
      show op s * Z s = 0
      have hB' : B (1 - s) = 0 := hB
      rw [g2, hB']; ring

end GeneralLinearForms.Proofs₂.GammaPolynomialGluing
