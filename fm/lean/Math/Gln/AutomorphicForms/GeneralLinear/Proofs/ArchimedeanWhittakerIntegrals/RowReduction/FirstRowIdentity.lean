import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.InductiveIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : SchwartzIntegralsWeakIdentity → LeftIntegrandIntegrable → RightIntegrandIntegrable → St_q1 := by
  intro ha hb hc 𝕜 _ _ _ μ hSD m W kL kR hW hkL hkR hFE a Φ x'
  have hμ := hSD.1
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have i1 : (Measure.pi fun _ : Fin (m + 1) => μ).IsAddHaarMeasure := inferInstance
  have i2 : SigmaFinite (Measure.pi fun _ : Fin (m + 1) => μ) := inferInstance
  have hh : (muM μ m (m + 1)).IsAddHaarMeasure := by unfold muM; infer_instance
  set A : (Fin m → Fin (m + 1) → 𝕜) → ℂ := fun x' => ∫ z, iLa W kL a Φ x' z ∂(Measure.pi fun _ => μ) with hA
  set B : (Fin m → Fin (m + 1) → 𝕜) → ℂ := fun x' => ∫ z, inductiveIdentityIntegrand μ W kR a Φ x' z ∂(Measure.pi fun _ => μ) with hB
  have cA : Continuous A := (hb 𝕜 μ hμ m 1 W kL hW hkL a Φ).2
  have cB : Continuous B := (hc 𝕜 μ hSD m 1 W kR hW hkR a Φ).2
  have cD : Continuous fun x => A x - B x := cA.sub cB
  have h0 : ∀ᵐ x ∂muM μ m (m + 1), A x - B x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero cD.locallyIntegrable fun g hg hs => ?_
    have hs' : HasCompactSupport fun x => ((g x : ℝ) : ℂ) := hs.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
    have hg' : ContDiff ℝ ∞ fun x => ((g x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hg
    have key := ha 𝕜 μ hSD m W kL kR hW hkL hkR hFE a Φ (hs'.toSchwartzMap hg')
    have e : ∀ x, (hs'.toSchwartzMap hg') x = ((g x : ℝ) : ℂ) := fun x => rfl
    simp only [e] at key
    have jA : Integrable (fun x => ((g x : ℝ) : ℂ) * A x) (muM μ m (m + 1)) :=
      ((continuous_ofReal.comp hg.continuous).mul cA).integrable_of_hasCompactSupport hs'.mul_right
    have jB : Integrable (fun x => ((g x : ℝ) : ℂ) * B x) (muM μ m (m + 1)) :=
      ((continuous_ofReal.comp hg.continuous).mul cB).integrable_of_hasCompactSupport hs'.mul_right
    have : ∀ x, g x • (A x - B x) = ((g x : ℝ) : ℂ) * A x - ((g x : ℝ) : ℂ) * B x := fun x => by rw [Complex.real_smul]; ring
    simp_rw [this]
    rw [integral_sub jA jB, sub_eq_zero]
    exact key
  have h1 : (fun x => A x - B x) = fun _ => 0 := (cD.ae_eq_iff_eq (muM μ m (m + 1)) continuous_const).1 h0
  exact sub_eq_zero.1 (congrFun h1 x')

end GeneralLinearForms.Proofs₂.FirstRowIdentity
