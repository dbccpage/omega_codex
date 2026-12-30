import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.HolomorphicFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Unfolding.SectionIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GroupIntegrals.QuotientIntegralHolomorphy
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.AnalyticContinuation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralHalfPlaneHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

lemma exists_inI_eq_eval_mul (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) : ∃ (x : GL (Fin r) 𝕜) (c : ℂ), ∀ F, inI F o t = F x * c := by
  by_cases h : ∀ i, t i ≠ 0
  · exact ⟨_, _, fun F => by unfold inI; rw [dif_pos h]⟩
  · exact ⟨1, 0, fun F => by unfold inI; rw [dif_neg h, mul_zero]⟩

def TranslatedZetaIntegrand (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜) (s : ℂ) (q : GL (Fin r) 𝕜 × (Fin r → 𝕜)) : ℂ :=
  inI (archZetaIntegrand hr (fun g => W (g * p.1)) (fun h => W' (h * p.2)) s) q.1 q.2

def TranslatedDualZetaIntegrand (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜) (s : ℂ) (q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × (Fin r → Fin (n - r - 1) → 𝕜)) : ℂ :=
  inI (dualZetaUnipotentIntegrand (fun g => W (g * p.1)) (fun h => W' (h * p.2)) s q.2) q.1.1 q.1.2

lemma differentiable_modulusPow_sub (t : 𝕜) (c : ℂ) : Differentiable ℂ fun s : ℂ => mp t (s - c) := by
  unfold mp; fun_prop

lemma modulusPow_det_sub_of_re_eq (x : GL (Fin r) 𝕜) (s s' c : ℂ) (h : s.re = s'.re) : ‖mp x.val.det (s - s')‖ = 1 ∧ mp x.val.det (s - c) = mp x.val.det (s - s') * mp x.val.det (s' - c) := by
  have hd : x.val.det ≠ 0 := (dt x).ne_zero
  refine ⟨?_, ?_⟩
  · rw [LeftTriangularIntegral.mp_norm hd, sub_re, h, sub_self, Real.rpow_zero]
  · rw [UnfoldingIntegrabilityBound.mp_add]; congr 1; ring

lemma differentiable_TL (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (p q) : Differentiable ℂ fun s => TranslatedZetaIntegrand hr W W' p s q := by
  obtain ⟨x, c, h⟩ := exists_inI_eq_eval_mul q.1 q.2
  unfold TranslatedZetaIntegrand; simp only [h]; unfold archZetaIntegrand
  exact ((differentiable_const _).mul (differentiable_modulusPow_sub _ _)).mul (differentiable_const _)

lemma differentiable_halfPlaneIntegrand (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (p q) : Differentiable ℂ fun s => TranslatedDualZetaIntegrand W W' p s q := by
  obtain ⟨x, c, h⟩ := exists_inI_eq_eval_mul q.1.1 q.1.2
  unfold TranslatedDualZetaIntegrand; simp only [h]; unfold dualZetaUnipotentIntegrand
  exact ((differentiable_const _).mul (differentiable_modulusPow_sub _ _)).mul (differentiable_const _)

lemma continuous_TL (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (hW : Continuous W) (hW' : Continuous W') (s q) : Continuous fun p => TranslatedZetaIntegrand hr W W' p s q := by
  obtain ⟨x, c, h⟩ := exists_inI_eq_eval_mul q.1 q.2
  unfold TranslatedZetaIntegrand; simp only [h]; unfold archZetaIntegrand
  exact (((hW.comp ((continuous_const_mul _).comp continuous_fst)).mul (hW'.comp ((continuous_const_mul _).comp continuous_snd))).mul continuous_const).mul continuous_const

lemma continuous_halfPlaneIntegrand (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (hW : Continuous W) (hW' : Continuous W') (s q) : Continuous fun p => TranslatedDualZetaIntegrand W W' p s q := by
  obtain ⟨x, c, h⟩ := exists_inI_eq_eval_mul q.1.1 q.1.2
  unfold TranslatedDualZetaIntegrand; simp only [h]; unfold dualZetaUnipotentIntegrand
  exact (((hW.comp ((continuous_const_mul _).comp continuous_fst)).mul (hW'.comp ((continuous_const_mul _).comp continuous_snd))).mul continuous_const).mul continuous_const

lemma TL_eq_unit_mul_of_re_eq (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s s' : ℂ) (hs : s.re = s'.re) (q) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ p, TranslatedZetaIntegrand hr W W' p s q = u * TranslatedZetaIntegrand hr W W' p s' q := by
  obtain ⟨x, c, h⟩ := exists_inI_eq_eval_mul q.1 q.2
  obtain ⟨u1, u2⟩ := modulusPow_det_sub_of_re_eq x s s' (((n : ℂ) - r) / 2) hs
  refine ⟨_, u1, fun p => ?_⟩
  unfold TranslatedZetaIntegrand; simp only [h]; unfold archZetaIntegrand
  rw [u2]; ring

lemma halfPlaneIntegrand_eq_unimodular_mul_of_re_eq (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s s' : ℂ) (hs : s.re = s'.re) (q) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ p, TranslatedDualZetaIntegrand W W' p s q = u * TranslatedDualZetaIntegrand W W' p s' q := by
  obtain ⟨x, c, h⟩ := exists_inI_eq_eval_mul q.1.1 q.1.2
  obtain ⟨u1, u2⟩ := modulusPow_det_sub_of_re_eq x s s' (((n : ℂ) - r) / 2) hs
  refine ⟨_, u1, fun p => ?_⟩
  unfold TranslatedDualZetaIntegrand; simp only [h]; unfold dualZetaUnipotentIntegrand
  rw [u2]; ring

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma measurable_TL (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (hW : Continuous W) (hW' : Continuous W') (p s) : Measurable (TranslatedZetaIntegrand hr W W' p s) := by
  refine IwasawaIntegrandMeasurability.measurable_inI_of_continuous _ ?_
  unfold archZetaIntegrand
  exact ((hW.comp ((continuous_mul_const _).comp (GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up 𝕜 hr))).mul (hW'.comp (continuous_mul_const _))).mul (GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.continuous_modulusCpow_det _)

lemma measurable_halfPlaneIntegrand (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (hW : Continuous W) (hW' : Continuous W') (p s) : Measurable (TranslatedDualZetaIntegrand W W' p s) := by
  have := RightTriangularIntegral.sc (𝕜 := 𝕜) (n := r)
  unfold TranslatedDualZetaIntegrand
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
  refine Measurable.mul (Measurable.mul (Measurable.mul ?_ ((hW'.comp (continuous_mul_const _)).measurable.comp hg)) ((GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation.continuous_modulusCpow_det _).measurable.comp hg)) ?_
  · exact (hW.comp ((continuous_mul_const _).comp (continuous_const_mul _))).measurable.comp (RightTriangularIntegral.hY_meas.comp (hg.prodMk measurable_snd))
  · exact Finset.measurable_prod _ fun i _ => (IwasawaIntegrandMeasurability.measurable_modulusPow _).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))

lemma inI_int (μ : Measure 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (p : GL (Fin n) 𝕜 × GL (Fin r) 𝕜) (s : ℂ) (o : GL (Fin r) 𝕜) (t : Fin r → 𝕜) :
    inI (archDualZetaIntegrand μ (fun g => W (g * p.1)) (fun h => W' (h * p.2)) s) o t = ∫ Y, TranslatedDualZetaIntegrand W W' p s ((o, t), Y) ∂muM μ r (n - r - 1) := by
  obtain ⟨x, c, h⟩ := exists_inI_eq_eval_mul o t
  unfold TranslatedDualZetaIntegrand; simp only [h]
  have key : ∀ (c1 c2 c3 : ℂ) (g : (Fin r → Fin (n - r - 1) → 𝕜) → ℂ), (∫ Y, g Y ∂muM μ r (n - r - 1)) * c1 * c2 * c3 = ∫ Y, g Y * c1 * c2 * c3 ∂muM μ r (n - r - 1) := by
    intro c1 c2 c3 g
    rw [integral_mul_const, integral_mul_const, integral_mul_const]
  exact key _ _ _ _

end GeneralLinearForms.Proofs₂.ZetaIntegralHalfPlaneHolomorphy
