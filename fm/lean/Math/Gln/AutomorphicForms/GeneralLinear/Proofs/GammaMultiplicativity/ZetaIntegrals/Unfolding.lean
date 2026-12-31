import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral

open NumberField IsDedekindDomain RamanujanSelberg Complex MeasureTheory
open scoped Classical ENNReal Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.TwistedZetaIntegral

theorem main : ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef4 → ConverseTheoremPreliminaries.UnfoldingIntegrable → ConverseTheoremPreliminaries.St_sum → GaugeIntegrableFarRight → WhittakerProductIntegrable → GlobalIntegralUnfolding := by
  intro hom hpsi hln hmat _ hunfN _ hL1w hwhw k _ _ _ m c A r hGg hNE
  obtain ⟨σ₀, hσ⟩ := hL1w k m A r hGg
  refine ⟨σ₀, fun s hs Ξ hMG hInv => ?_⟩
  obtain ⟨hlc, hlm, hlr⟩ := (hom k m).lnd
  have hl1 : ln (1 : (Ad k)ˣ) = 0 := by
    have := (hln k).mul 1 1
    rw [mul_one] at this; linarith
  have hlu : ∀ y : G k m, Uni y → lnd y = 0 := fun y hy => by
    unfold lnd; rw [((hmat (Ad k) m).z0 y).2.2.2.2.2.2 hy, hl1]
  have hE : Continuous fun g : G k m => exp (s * lnd g) := by
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hlc))
  have hAm : Measurable fun g => A g * exp (s * lnd g) := (hGg.1.mul hE).measurable
  have hNE' : IsUnipotentEquivariant₃ c fun g => A g * exp (s * lnd g) := by
    intro y g hy
    simp only
    rw [hNE y g hy, hlm, hlu y hy, zero_add]; ring
  have hfin : ∫⁻ h, ‖A h * exp (s * lnd h)‖ₑ * ENNReal.ofReal (hN h ^ r) ∂qm k m 0 < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) (hσ s.re hs)
    refine lintegral_congr fun h => ?_
    have hN0 : 0 ≤ hN h ^ r := by
      apply pow_nonneg
      unfold hN
      apply Real.iInf_nonneg
      intro y
      unfold hh
      exact mul_nonneg (add_nonneg zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _))) (finprod_nonneg fun v => le_trans zero_le_one (le_max_left _ _))
    rw [enorm_mul, mul_assoc]
    congr 1
    rw [ENNReal.ofReal_mul hN0, mul_comm]
    congr 1
    rw [← ofReal_norm, Complex.norm_exp]
    congr 2
    simp
  obtain ⟨i1, i2, e1⟩ := hwhw k m c _ Ξ r hAm hNE' hMG hInv hfin
  have hB : sumOverUnipotentCosets (fun g => A g * exp (s * lnd g) * Ξ g) = fun g => sumOverUnipotentCosets A g * Ξ g * exp (s * lnd g) := by
    funext g
    unfold sumOverUnipotentCosets
    rw [← tsum_mul_right, ← tsum_mul_right]
    refine tsum_congr fun γ => ?_
    show A _ * exp (s * lnd (rat γ.out * g)) * Ξ (rat γ.out * g) = _
    rw [hlm, hlr, zero_add, hInv _ _ (((hmat k m).z0 _).2.2.2.2.1)]
    ring
  obtain ⟨j1, j2⟩ := hunfN k m (fun g => A g * exp (s * lnd g) * Ξ g) (hAm.mul hMG.1.measurable) (by
    intro γ g hγ
    show A _ * exp (s * lnd (rat γ * g)) * Ξ (rat γ * g) = _
    have hM := ((hmat k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 γ
    have hu : Uni (rat γ : G k m) := ((hmat (Ad k) m).z0 _).1.mpr (hM.2.2.1 0 hγ)
    have hs0 : sup 0 (rat γ : G k m) = algebraMap k (Ad k) (sup 0 γ) := hM.2.1 0
    rw [hNE _ _ hu, hlm, hlr, zero_add, hInv _ _ (((hmat k m).z0 _).2.2.2.2.1), hs0, ← map_mul, (hpsi k).2.2.2.1, one_mul]) i1
  rw [hB] at j1 j2
  refine ⟨j1, ?_⟩
  rw [j2, e1]
  unfold zt
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  simp only; ring

end GeneralLinearForms.Proofs₂.TwistedZetaIntegral
