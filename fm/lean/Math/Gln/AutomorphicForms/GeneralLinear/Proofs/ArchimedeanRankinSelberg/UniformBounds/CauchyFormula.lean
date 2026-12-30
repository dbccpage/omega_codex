import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UniformBounds.GammaFamilies

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformStripBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.UniformVerticalStripBound

structure ExpBoundedOnVerticalLine (F : ℂ → ℂ → ℂ) (x : ℝ) : Prop where
  ct : ∀ z ∈ Metric.ball (0 : ℂ) 2, Continuous fun y : ℝ => F z ((x : ℂ) + y * I)
  dz : ∀ y : ℝ, DifferentiableOn ℂ (fun z => F z ((x : ℂ) + y * I)) (Metric.ball 0 2)
  bd : ∃ C c : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 2, ∀ y : ℝ, ‖F z ((x : ℂ) + y * I)‖ ≤ C * Real.exp (c * |y|)

theorem Kcg (F G : ℂ → ℂ) (x : ℝ) (s : ℂ) (h : ∀ y : ℝ, F ((x : ℂ) + y * I) = G ((x : ℂ) + y * I)) : ArchimedeanRankinSelberg.GaussianCauchyIntegral F x s = ArchimedeanRankinSelberg.GaussianCauchyIntegral G x s := by
  unfold ArchimedeanRankinSelberg.GaussianCauchyIntegral
  congr 1; funext y; rw [h]

theorem cauchy_two_pi_mul_eq_Kc_sub_Kc (hcau : St_cau) (Fn : ℂ → ℂ) (b : ℝ) (hb : 0 < b) (hd : Differentiable ℂ Fn) (hg : ∀ a' b' : ℝ, ∃ C c : ℝ, ∀ s : ℂ, a' ≤ s.re → s.re ≤ b' → ‖Fn s‖ ≤ C * Real.exp (c * |s.im|))
    (s : ℂ) (h1 : -b < s.re) (h2 : s.re < b) : 2 * Real.pi * Fn s = ArchimedeanRankinSelberg.GaussianCauchyIntegral Fn b s - ArchimedeanRankinSelberg.GaussianCauchyIntegral Fn (-b) s := by
  obtain ⟨C, c, hC⟩ := hg (-b) b
  exact hcau Fn (-b) b C c (by linarith) hd.differentiableOn hC s h1 h2

theorem carry (hcau : St_cau) (hkch : LineIntegralHolomorphicInParameter) (b : ℝ) (hb : 0 < b) (AR AL BR BL eL rG H : ℂ → ℂ → ℂ)
    (oAR : ExpBoundedOnVerticalLine AR b) (oAL : ExpBoundedOnVerticalLine AL (-b)) (oBR : ExpBoundedOnVerticalLine BR b) (oBL : ExpBoundedOnVerticalLine BL (-b))
    (deL : ∀ w, Differentiable ℂ fun z => eL z w) (drG : ∀ w, Differentiable ℂ fun z => rG z w)
    (hH : ∀ z ∈ Metric.ball (0 : ℂ) 2, IsEntireBoundedInStrips (H z) ∧ (∀ y : ℝ, H z ((b : ℂ) + y * I) = BR z ((b : ℂ) + y * I)) ∧ ∀ y : ℝ, H z (((-b : ℝ) : ℂ) + y * I) = BL z (((-b : ℝ) : ℂ) + y * I))
    (hE : ∀ᶠ z in 𝓝 (1 : ℂ), ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ a' b' : ℝ, ∃ C c : ℝ, ∀ s : ℂ, a' ≤ s.re → s.re ≤ b' → ‖E s‖ ≤ C * Real.exp (c * |s.im|)) ∧
      (∀ y : ℝ, E ((b : ℂ) + y * I) = AR z ((b : ℂ) + y * I)) ∧ (∀ y : ℝ, E (((-b : ℝ) : ℂ) + y * I) = AL z (((-b : ℝ) : ℂ) + y * I)) ∧ ∀ w, E w * eL z w = H z w * rG z w)
    (s : ℂ) (h1 : -b < s.re) (h2 : s.re < b) :
    (ArchimedeanRankinSelberg.GaussianCauchyIntegral (AR 0) b s - ArchimedeanRankinSelberg.GaussianCauchyIntegral (AL 0) (-b) s) * eL 0 s = 2 * Real.pi * H 0 s * rG 0 s := by
  have n1 : s.re ≠ b := h2.ne
  have n2 : s.re ≠ -b := h1.ne'
  obtain ⟨C1, c1, b1⟩ := oAR.bd
  obtain ⟨C2, c2, b2⟩ := oAL.bd
  obtain ⟨C3, c3, b3⟩ := oBR.bd
  obtain ⟨C4, c4, b4⟩ := oBL.bd
  have k1 := (hkch AR b C1 c1 2 oAR.ct oAR.dz b1).1 s n1
  have k2 := (hkch AL (-b) C2 c2 2 oAL.ct oAL.dz b2).1 s n2
  have k3 := (hkch BR b C3 c3 2 oBR.ct oBR.dz b3).1 s n1
  have k4 := (hkch BL (-b) C4 c4 2 oBL.ct oBL.dz b4).1 s n2
  have hHK : ∀ z ∈ Metric.ball (0 : ℂ) 2, 2 * Real.pi * H z s = ArchimedeanRankinSelberg.GaussianCauchyIntegral (BR z) b s - ArchimedeanRankinSelberg.GaussianCauchyIntegral (BL z) (-b) s := by
    intro z hz
    obtain ⟨hbs, e1, e2⟩ := hH z hz
    rw [cauchy_two_pi_mul_eq_Kc_sub_Kc hcau (H z) b hb hbs.1 (fun a' b' => by
      obtain ⟨C, hC⟩ := hbs.2 a' b'
      exact ⟨C, 0, fun s h1 h2 => by simpa using hC s h1 h2⟩) s h1 h2, Kcg _ _ b s e1, Kcg _ _ (-b) s e2]
  set D : ℂ → ℂ := fun z => (ArchimedeanRankinSelberg.GaussianCauchyIntegral (AR z) b s - ArchimedeanRankinSelberg.GaussianCauchyIntegral (AL z) (-b) s) * eL z s - (ArchimedeanRankinSelberg.GaussianCauchyIntegral (BR z) b s - ArchimedeanRankinSelberg.GaussianCauchyIntegral (BL z) (-b) s) * rG z s with hD
  have dD : DifferentiableOn ℂ D (Metric.ball 0 2) := ((k1.sub k2).mul (deL s).differentiableOn).sub ((k3.sub k4).mul (drG s).differentiableOn)
  have m1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simp
  have m0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by simp
  have hev : D =ᶠ[𝓝 (1 : ℂ)] 0 := by
    filter_upwards [hE, Metric.isOpen_ball.mem_nhds m1] with z hz hzb
    obtain ⟨E, dE, gE, e1, e2, e3⟩ := hz
    have c1' := cauchy_two_pi_mul_eq_Kc_sub_Kc hcau E b hb dE gE s h1 h2
    rw [Kcg _ _ b s e1, Kcg _ _ (-b) s e2] at c1'
    show (ArchimedeanRankinSelberg.GaussianCauchyIntegral (AR z) b s - ArchimedeanRankinSelberg.GaussianCauchyIntegral (AL z) (-b) s) * eL z s - (ArchimedeanRankinSelberg.GaussianCauchyIntegral (BR z) b s - ArchimedeanRankinSelberg.GaussianCauchyIntegral (BL z) (-b) s) * rG z s = 0
    rw [← c1', ← hHK z hzb]
    linear_combination (2 * Real.pi : ℂ) * e3 s
  have hz0 := (dD.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 2).isPreconnected m1 hev m0
  have : (ArchimedeanRankinSelberg.GaussianCauchyIntegral (AR 0) b s - ArchimedeanRankinSelberg.GaussianCauchyIntegral (AL 0) (-b) s) * eL 0 s - (ArchimedeanRankinSelberg.GaussianCauchyIntegral (BR 0) b s - ArchimedeanRankinSelberg.GaussianCauchyIntegral (BL 0) (-b) s) * rG 0 s = 0 := hz0
  rw [← hHK 0 m0] at this
  linear_combination this

end GeneralLinearForms.Proofs₂.UniformStripBound
