import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Unfolding.SectionIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightMeasurability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GroupIntegrals.QuotientIntegralHolomorphy

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegralHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

def T (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜)) : ℂ :=
  inI (fun x => dualZetaUnipotentIntegrand W W' 0 q.2 x * k (dt x)) q.1.1 q.1.2

lemma T_bound (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (C σ : ℝ) (hk : ∀ t, ‖k t‖ ≤ C * md t.val ^ σ) (q) :
    ‖T W W' k q‖ ≤ C * ‖inI (dualZetaUnipotentIntegrand W W' (σ : ℂ) q.2) q.1.1 q.1.2‖ := by
  unfold T inI
  by_cases h : ∀ i, q.1.2 i ≠ 0
  · rw [dif_pos h, dif_pos h]
    set x := dg (fun i => Units.mk0 _ (h i)) * q.1.1
    unfold dualZetaUnipotentIntegrand
    have hd : x.val.det ≠ 0 := (dt x).ne_zero
    have e : mp x.val.det ((σ : ℂ) - ((n : ℂ) - r) / 2) = mp x.val.det (0 - ((n : ℂ) - r) / 2) * ((md x.val.det ^ σ : ℝ) : ℂ) := by
      rw [UnfoldingIntegrabilityBound.mp_real hd, UnfoldingIntegrabilityBound.mp_add]; congr 1; ring
    rw [e]
    simp only [norm_mul]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (UnfoldingIntegrabilityBound.zero_lt_modulus_of_ne hd).le _)]
    have := hk (dt x)
    have e2 : (dt x).val = x.val.det := rfl
    rw [e2] at this
    calc _ ≤ ‖W (sg n ^ r * hY x q.2)‖ * ‖W' x‖ * ‖mp x.val.det (0 - ((n : ℂ) - r) / 2)‖ * (C * md x.val.det ^ σ) * ‖∏ i : Fin r, mp (q.1.2 i) (2 * i.val - r)‖ := by gcongr
      _ = _ := by ring
  · rw [dif_neg h, dif_neg h]; simp

lemma T_diff (W : GL (Fin n) 𝕜 → ℂ) (W' : ℂ → GL (Fin r) 𝕜 → ℂ) (k : ℂ → 𝕜ˣ → ℂ) (U : Set ℂ) (h1 : ∀ x, DifferentiableOn ℂ (fun z => W' z x) U)
    (h2 : ∀ t, DifferentiableOn ℂ (fun z => k z t) U) (q) : DifferentiableOn ℂ (fun z => T W (W' z) (k z) q) U := by
  unfold T inI
  by_cases h : ∀ i, q.1.2 i ≠ 0
  · simp only [dif_pos h]
    unfold dualZetaUnipotentIntegrand
    exact (((((differentiableOn_const _).mul (h1 _)).mul (differentiableOn_const _)).mul (h2 _)).mul (differentiableOn_const _))
  · simp only [dif_neg h]; exact differentiableOn_const _

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma T_meas (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (hW : Continuous W) (hW' : Continuous W') (hk : Continuous k) : Measurable (T W W' k) := by
  have := RightTriangularIntegral.sc (𝕜 := 𝕜) (n := r)
  unfold T
  simp only [IwasawaIntegrandMeasurability.inI_eq_ite]
  have hV : MeasurableSet {q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) | ∀ i, q.1.2 i ≠ 0} := by
    have : {q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) | ∀ i, q.1.2 i ≠ 0} = ⋂ i, {q | q.1.2 i ≠ 0} := by ext p; simp
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    exact (measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)) measurable_const).compl
  refine Measurable.ite hV ?_ measurable_const
  have hd : Measurable fun t : Fin r → 𝕜 => (of.symm (diagonal t) : Mx r 𝕜) := by
    refine measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_
    show Measurable fun t : Fin r → 𝕜 => diagonal t a b
    by_cases hab : a = b
    · subst hab; simpa using measurable_pi_apply a
    · simp [Matrix.diagonal_apply_ne _ hab]
  have hg : Measurable fun q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜) => gm (of.symm (diagonal q.1.2)) * q.1.1 :=
    ((GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_meas.comp hd).comp (measurable_snd.comp measurable_fst)).mul (measurable_fst.comp measurable_fst)
  unfold dualZetaUnipotentIntegrand
  simp only [mul_assoc]
  refine Measurable.mul ?_ (Measurable.mul (hW'.measurable.comp hg) ?_)
  · exact (hW.comp (continuous_const_mul _)).measurable.comp (RightTriangularIntegral.hY_meas.comp (hg.prodMk measurable_snd))
  · simp only [← mul_assoc]
    refine ((UnfoldingIntegrabilityBound.measurable_mp_det_mul_comp_dt k hk _).comp hg).mul ?_
    exact Finset.measurable_prod _ fun i _ => (IwasawaIntegrandMeasurability.measurable_modulusPow _).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))

lemma inI_int (μ : Measure 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) :
    inI (fun h => archDualZetaIntegrand μ W W' 0 h * k (dt h)) o t = ∫ Y, T W W' k ((o, t), Y) ∂muM μ r (n - r - 1) := by
  unfold T inI
  by_cases h : ∀ i, t i ≠ 0
  · simp only [dif_pos h]
    have key : ∀ (c1 c2 c3 c4 : ℂ) (g : (Fin r → Fin (n - r - 1) → 𝕜) → ℂ), (∫ Y, g Y ∂muM μ r (n - r - 1)) * c1 * c2 * c3 * c4 = ∫ Y, g Y * c1 * c2 * c3 * c4 ∂muM μ r (n - r - 1) := by
      intro c1 c2 c3 c4 g
      rw [integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
    exact key _ _ _ _ _
  · simp only [dif_neg h]; simp

end GeneralLinearForms.Proofs₂.IwasawaIntegralHolomorphy
