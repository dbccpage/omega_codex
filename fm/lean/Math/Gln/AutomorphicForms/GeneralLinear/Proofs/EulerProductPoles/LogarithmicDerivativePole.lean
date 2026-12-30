import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open Complex Filter Topology Set Metric NumberField RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LogarithmicDerivativePole
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.EulerProductPoles.St_eul → GeneralLinearForms.EulerProductPoles.EulerProductPoleOrder₂ := by
  intro hq1 heul k _ _ S n m γ H u J hS hE hJ
  obtain ⟨C, hC⟩ := heul k n
  have hL := (hC S γ _ hS hE).1
  set c : ℂ := 1 + u * I with hc
  have hsc : ∀ s : ℂ, s - 1 - u * I = s - c := fun s => by rw [hc]; ring
  have key : ∀ x : ℝ, 2 < x →
      -logDeriv (fun s => H s / (s - 1 - u * I) ^ m) x = -logDeriv H x + m / ((x:ℂ) - c) := by
    intro x hx
    obtain ⟨hL0, hLa, _⟩ := hL x (by simpa using hx)
    have hxc : (x:ℂ) - c ≠ 0 := by
      intro h
      have h1 := congrArg Complex.re h
      simp [hc] at h1
      linarith
    have hP0 : ((x:ℂ) - 1 - u * I) ^ m ≠ 0 := by rw [hsc]; exact pow_ne_zero _ hxc
    have hH0 : H x ≠ 0 := by intro h; apply hL0; simp [h]
    have hPd : ∀ s : ℂ, DifferentiableAt ℂ (fun s : ℂ => (s - 1 - u * I) ^ m) s := fun s => by fun_prop
    have hHd : DifferentiableAt ℂ H x := by
      have hev : (fun s => (H s / (s - 1 - u * I) ^ m) * (s - 1 - u * I) ^ m) =ᶠ[𝓝 (x:ℂ)] H := by
        have hne : ∀ᶠ s in 𝓝 (x:ℂ), (s - 1 - u * I) ^ m ≠ 0 := ((hPd x).continuousAt).eventually_ne hP0
        filter_upwards [hne] with s hs
        exact div_mul_cancel₀ _ hs
      exact ((hLa.differentiableAt).mul (hPd x)).congr_of_eventuallyEq hev.symm
    rw [logDeriv_fun_div (x:ℂ) hH0 hP0 hHd (hPd x)]
    rw [show (fun s : ℂ => (s - 1 - u * I) ^ m) = (fun s : ℂ => (s - c) ^ m) from funext fun s => by rw [hsc]]
    have hpow := logDeriv_fun_pow (f := fun s : ℂ => s - c) (x := (x:ℂ)) (by fun_prop) m
    have hlin : logDeriv (fun s : ℂ => s - c) x = 1 / ((x:ℂ) - c) := by
      rw [logDeriv_apply]; simp
    rw [hpow, hlin]
    ring
  refine ⟨fun s => if u = 0 then -logDeriv H s else -logDeriv H s + m / (s - c), fun x hx => ?_, ?_⟩
  · obtain ⟨hHa, hH0⟩ := hJ x hx
    have hld : AnalyticAt ℂ (logDeriv H) x := by
      unfold logDeriv
      exact hHa.deriv.div hHa hH0
    by_cases hu : u = 0
    · simp only [hu, ↓reduceIte]; exact hld.neg
    · simp only [hu, ↓reduceIte]
      have hxc : (x:ℂ) - c ≠ 0 := by
        intro h
        apply hu
        have h1 := congrArg Complex.im h
        simpa [hc] using h1
      exact hld.neg.add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hxc)
  · filter_upwards [eventually_gt_atTop 2] with x hx
    have hs := (hL x (by simpa using hx)).2.2
    rw [key x hx] at hs
    have e : (fun p => lw S (ps 1 γ) p * ((Qp p ^ (-x) : ℝ) : ℂ)) =
        fun p => lw S (ps 1 γ) p * (Qp p : ℂ) ^ (-(x:ℂ)) := by
      funext p
      have hQ : 0 ≤ Qp p := pow_nonneg (by linarith [(hq1 k).1 p.1]) _
      rw [Complex.ofReal_cpow hQ, Complex.ofReal_neg]
    rw [e]
    convert hs using 1
    by_cases hu : u = 0
    · simp [hu, hc]
    · simp [hu]

end GeneralLinearForms.Proofs₂.LogarithmicDerivativePole
