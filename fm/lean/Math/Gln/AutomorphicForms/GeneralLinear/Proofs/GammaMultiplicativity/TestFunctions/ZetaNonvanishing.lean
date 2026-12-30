import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.ZetaIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionZetaNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

theorem nz (hmat : ReductionTheory.St_mat) (hvol : ReductionTheory.St_vol) (h1 : ReductionTheory.St_eu1) (S₀ : Finset (Pl k)) (F : G k m → ℂ) (F₀ : ℂ) (ε' : ℝ) (M' : (Ad k)ˣ)
    (hF : Continuous F) (hZ : IsInvariantUnipotentTrivialColumns 0 F) (hε : 0 < ε') (hε' : ε' ≤ 1 / 2) (hM : IsModulus₂ Set.univ M')
    (hI : Integrable F ((qm k m 0).restrict (ZetaIntegrationDomain k m S₀)))
    (hp : ∀ h, (∀ u ∉ S₀, NK u h) → 0 ≤ (F h / F₀).re) (hn : ∀ y, Near Set.univ ε' M' y → 1 / 2 ≤ (F y / F₀).re) :
    ∫ h in ZetaIntegrationDomain k m S₀, F h ∂qm k m 0 ≠ 0 := by
  intro h0
  have hD := (isClosed_Dm (m := m) h1 S₀).measurableSet
  have hg : Continuous fun h => (F h / F₀).re := by fun_prop
  have hI2 : Integrable (fun h => F h / F₀) ((qm k m 0).restrict (ZetaIntegrationDomain k m S₀)) := hI.div_const _
  have e1 : ∫ h in ZetaIntegrationDomain k m S₀, (F h / F₀).re ∂qm k m 0 = 0 := by
    have := Complex.reCLM.integral_comp_comm hI2
    simp only [Complex.reCLM_apply] at this
    rw [this, integral_div, h0]; simp
  have e2 := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem hD fun h hh => hp h hh)
    (Complex.reCLM.integrable_comp hI2)).1 e1
  obtain ⟨c, A, hc, hv⟩ := hvol k m
  obtain ⟨-, -, hv3⟩ := hv ε' M' hε hε' hM
  have e3 := hv3 ((ZetaIntegrationDomain k m S₀).indicator fun h => ENNReal.ofReal (2 * (F h / F₀).re))
    ((by fun_prop : Measurable fun h => ENNReal.ofReal (2 * (F h / F₀).re)).indicator hD) ?_ ?_
  · rw [lintegral_indicator hD] at e3
    have e4 : ∫⁻ h in ZetaIntegrationDomain k m S₀, ENNReal.ofReal (2 * (F h / F₀).re) ∂qm k m 0 = 0 := by
      rw [lintegral_congr_ae (g := fun _ => 0)]
      · simp
      · filter_upwards [e2] with h hh
        have : (F h / F₀).re = 0 := hh
        simp [this]
    rw [e4, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at e3
    have : 0 < c * ε' ^ A * Real.exp (A * ln M') := by positivity
    linarith
  · intro γ g hγ
    have hz : IsUnipotentTrivialColumns₂ 0 (rat γ : G k m) := by
      have h2 : IsUnipotentFromRow 0 (rat γ : G k m) := (((hmat k m).map _ (algebraMap k (Ad k))).2.2.2 γ).2.2.1 0 hγ
      exact ((hmat (Ad k) m).z0 _).2.1.1 (((hmat (Ad k) m).z0 _).1.2 h2)
    by_cases hgD : g ∈ ZetaIntegrationDomain k m S₀
    · rw [Set.indicator_of_mem hgD, Set.indicator_of_mem ((mul_mem_Dm_iff_of_zs hmat S₀ _ g hz).2 hgD), hZ _ _ hz]
    · rw [Set.indicator_of_notMem hgD, Set.indicator_of_notMem (fun h => hgD ((mul_mem_Dm_iff_of_zs hmat S₀ _ g hz).1 h))]
  · intro y hy
    rw [Set.indicator_of_mem (mem_domain_of_near S₀ ε' M' y hy)]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by have := hn y hy; linarith)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.ReductionTheoryDef4 → ReductionTheory.St_mod → ReductionTheory.St_vol → ReductionTheory.St_eu1 → St_lap → IntegralOnUnipotentCompactDomain := by
  intro _ _ _ hmat hom _ hmod hvol h1 hlap k _ _ _ m S₀ F F₀ ε' M' hF hZ hF0 hε hε' hM hs hp hn
  have hi := integ hmat hom hmod h1 S₀ F hF hZ hs
  constructor
  · have h2 := hlap (G k m) ((qm k m 0).restrict (ZetaIntegrationDomain k m S₀)) lnd F (hom k m).lnd.1.measurable hi
    exact h2.comp (differentiable_id.sub_const (1 / 2 : ℂ))
  · have h3 := hi 0
    simp only [ofReal_zero, zero_mul, exp_zero, mul_one] at h3
    simp only [sub_self, zero_mul, exp_zero, mul_one]
    exact nz hmat hvol h1 S₀ F F₀ ε' M' hF hZ hε hε' hM h3 hp hn

end GeneralLinearForms.Proofs₂.TestFunctionZetaNonvanishing
