import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZerosUnderRotations

open Complex Polynomial Filter
open scoped Topology

namespace GeneralLinearForms.Proofs₂.AnalyticBox

theorem key (G : ℂ → ℂ) (q : ℝ) (Z : Set ℂ) (hq : 1 < q) (hG : Differentiable ℂ G) (hG0 : G ≠ 0)
    (hZ : Z.Infinite) (hZ1 : ∀ ζ ∈ Z, ‖ζ‖ = 1) (z : ℂ) (hz : z ≠ 0)
    (h : ∀ ζ ∈ Z, ∀ s : ℂ, ζ * (q : ℂ) ^ (-s) = z → G s = 0) : False := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hl : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hlc : ((Real.log q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hl
  set f : ℂ → ℂ := fun ζ => -(Complex.log (z / ζ)) / (Real.log q : ℂ) with hf
  have hne : ∀ ζ ∈ Z, ζ ≠ 0 := fun ζ hζ h0 => by
    have := hZ1 ζ hζ; rw [h0] at this; simp at this
  have hpow : ∀ ζ ∈ Z, (q : ℂ) ^ (-(f ζ)) = z / ζ := fun ζ hζ => by
    rw [Complex.cpow_def_of_ne_zero hqc, ← Complex.ofReal_log hq0.le, hf]
    have : ((Real.log q : ℝ) : ℂ) * -(-(Complex.log (z / ζ)) / (Real.log q : ℂ)) = Complex.log (z / ζ) := by
      field_simp
    rw [this, Complex.exp_log (div_ne_zero hz (hne ζ hζ))]
  have hinj : Set.InjOn f Z := fun a ha b hb hab => by
    have h1 := hpow a ha
    rw [hab, hpow b hb] at h1
    have ha0 := hne a ha
    have hb0 := hne b hb
    field_simp at h1
    exact h1
  have hS : (f '' Z).Infinite := hZ.image hinj
  have hsub : f '' Z ⊆ Metric.closedBall 0 ((|Real.log ‖z‖| + Real.pi) / ‖((Real.log q : ℝ) : ℂ)‖) := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [mem_closedBall_zero_iff, hf]
    simp only [norm_div, norm_neg]
    gcongr
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im, norm_div, hZ1 ζ hζ, div_one]
    have := Complex.abs_arg_le_pi (z / ζ)
    linarith
  obtain ⟨x, -, hx⟩ := hS.exists_accPt_of_subset_isCompact (isCompact_closedBall _ _) hsub
  have hfr : ∃ᶠ w in 𝓝[≠] x, G w = (0 : ℂ → ℂ) w := by
    have := accPt_iff_frequently_nhdsNE.mp hx
    refine this.mono ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    refine h ζ hζ _ ?_
    rw [hpow ζ hζ]
    field_simp [hne ζ hζ]
  have hA : AnalyticOnNhd ℂ G Set.univ := hG.differentiableOn.analyticOnNhd isOpen_univ
  have h0 : AnalyticOnNhd ℂ (0 : ℂ → ℂ) Set.univ := fun _ _ => analyticAt_const
  exact hG0 (hA.eq_of_frequently_eq h0 hfr)

theorem main : GeneralLinearForms.GammaMultiplicativity.ZerosUnderRotationsCoprime := by
  intro P Q G₁ G₂ q Z hq hPQ hG₁ hG₂ h1 h2 hZ hZ1 hA hB z hz
  obtain ⟨a, b, hab⟩ := hPQ
  have hev : a.eval z * P.eval z + b.eval z * Q.eval z = 1 := by
    have := congrArg (Polynomial.eval z) hab
    simpa using this
  constructor
  · intro hP
    have hQ : Q.eval z ≠ 0 := fun hQ => by rw [hP, hQ] at hev; simp at hev
    refine key G₁ q Z hq hG₁ h1 hZ hZ1 z hz fun ζ hζ s hs => ?_
    obtain ⟨j, c, b', hc, hid⟩ := hA ζ hζ
    have := hid s
    rw [hs, hP] at this
    simpa [hc, hQ, Complex.exp_ne_zero] using this.symm
  · intro hQ
    have hP : P.eval z ≠ 0 := fun hP => by rw [hP, hQ] at hev; simp at hev
    refine key G₂ q Z hq hG₂ h2 hZ hZ1 z hz fun ζ hζ s hs => ?_
    obtain ⟨j, c, b', hc, hid⟩ := hB ζ hζ
    have := hid s
    rw [hs, hQ] at this
    simpa [hP] using this

end GeneralLinearForms.Proofs₂.AnalyticBox
