import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Localisation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergDescent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem lo0 {𝕜 : Type} [RCLike 𝕜] {i l : ℕ} : lo (0 : Fin l → Fin i → 𝕜) = 1 := by
  apply Units.ext
  have : (of (0 : Fin l → Fin i → 𝕜)) = 0 := rfl
  simp [lo, this, Matrix.fromBlocks_one]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.FactorKernelDecayContourShift → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → ArchimedeanWhittakerIntegrals.WeakEquationConvolution → WeakEquationRightTranslate → WeakEquationOfAtOne → ExistsDescentTestFunction → DescentLeftSideIntegral → DescentRightSideIntegral → DescentSidesContinuous → EqOfTestIntegralsEq → St_dn := by
  intro hch hkd hcv hfc hrt htl hdsl hdnL hdnR hdct hdlc 𝕜 _ _ _ μ hμ l x i kL kR F hkL hkR hLG hinv hchar hFE g
  have hκL : IsRapidDecayAtZeroAndInfinity (fun t : 𝕜ˣ => leftFactorKernel (i + x.1) t / ch x t) := ((hch 𝕜).2.2.2.2.2.2.2 _ (hkd 𝕜 (i + x.1)).1).2.1 x
  have hκR : IsRapidDecayAtZeroAndInfinity (fun t : 𝕜ˣ => rightFactorKernel (i + x.1) t / ch x t) := ((hch 𝕜).2.2.2.2.2.2.2 _ (hkd 𝕜 (i + x.1)).2.1).2.1 x
  have hKL := (hcv 𝕜 μ hμ.1 kL _ hkL hκR).2.1
  have hKR := (hcv 𝕜 μ hμ.1 kR _ hkR hκL).2.1
  refine htl 𝕜 μ hμ.1 l _ _ _ fun a Θ => ?_
  have c1 := (hdct 𝕜 μ hμ l _ F g Θ hKL hLG).1
  have c2 := (hdct 𝕜 μ hμ l _ F g Θ hKR hLG).2
  have key := hdlc 𝕜 μ hμ.1 l x _ _ a c1 c2 ?_ (0, a)
  · have hφ : dF F g (0 : Fin l → Fin 1 → 𝕜) = fun h : GL (Fin l) 𝕜 => F (bl 1 h * g) * mp h.val.det (1 / 2) := by
      funext h; simp [dF, lo0]
    simp only [hφ] at key
    simpa [FEa, sL, sR] using key
  · intro α η hα1 hα2 hα3 hη1 hη2
    have := hμ.1
    have := FiniteDimensional.proper_rclike 𝕜 𝕜
    have j1 : (Measure.pi fun _ : Fin l => μ).IsAddHaarMeasure := inferInstance
    have j2 : SigmaFinite (Measure.pi fun _ : Fin l => μ) := inferInstance
    have : (muM μ 1 l).IsAddHaarMeasure := by unfold muM; infer_instance
    let b : ContDiffBump (0 : Fin 1 → Fin l → 𝕜) := ⟨1, 2, one_pos, by norm_num⟩
    let ρ : (Fin 1 → Fin l → 𝕜) → ℂ := fun u => ((b u : ℝ) : ℂ)
    have hρ1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := Complex.ofRealCLM.contDiff.comp b.contDiff
    have hρ2 : HasCompactSupport ρ := b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
    have hρ3 : (∫ u, ρ u ∂muM μ 1 l) ≠ 0 := by
      simp only [ρ]; rw [integral_complex_ofReal]
      exact_mod_cast (b.integral_pos (μ := muM μ 1 l)).ne'
    obtain ⟨Ψ, a₀, hDT⟩ := hdsl 𝕜 μ hμ l α ρ η Θ hα1 hα2 hα3 hρ1 hρ2 hη1 hη2
    have hfe := hfc 𝕜 μ hμ (1 + l) _ (MonoidHom.id _) F _ kL kR hLG hκL hkL hkR hFE
    have hfe' := hrt 𝕜 μ hμ.1 (1 + l) _ (MonoidHom.id _) _ _ F g hfe a Ψ 1
    have e0 : sL μ (cvU μ (fun t => leftFactorKernel (i + x.1) t / ch x t) kL) (fun y => F (y * g)) a Ψ = sR μ (cvU μ (fun t => leftFactorKernel (i + x.1) t / ch x t) kR) (fun y => F (y * g)) a Ψ := by
      simpa [sL, sR] using hfe'
    rw [hdnL 𝕜 μ hμ l x i kL kR F hkL hkR hLG hinv hchar α ρ η Θ Ψ a₀ hα1 hα2 hα3 hη1 hη2 hDT a g,
      hdnR 𝕜 μ hμ l x i kL kR F hkL hkR hLG hinv hchar α ρ η Θ Ψ a₀ hα1 hα2 hα3 hη1 hη2 hDT a g] at e0
    exact mul_left_cancel₀ hρ3 e0

end GeneralLinearForms.Proofs₂.RankinSelbergDescent
