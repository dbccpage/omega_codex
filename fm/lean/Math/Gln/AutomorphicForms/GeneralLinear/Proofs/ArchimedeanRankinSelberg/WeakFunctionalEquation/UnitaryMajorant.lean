import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GroupIntegrals.QuotientIntegralHolomorphy
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightMeasurability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.Units
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergBase.Fubini

open Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaIntegralWithKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n r : ℕ}

def D (p : GL (Fin r) 𝕜 × (Fin r → 𝕜)) : GL (Fin r) 𝕜 := gm (of.symm (diagonal p.2)) * p.1

theorem D_meas : Measurable (D : GL (Fin r) 𝕜 × (Fin r → 𝕜) → GL (Fin r) 𝕜) := by
  have hd : Measurable fun t : Fin r → 𝕜 => (of.symm (diagonal t) : Mx r 𝕜) := by
    refine measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_
    show Measurable fun t : Fin r → 𝕜 => diagonal t a b
    by_cases hab : a = b
    · subst hab; simpa using measurable_pi_apply a
    · simp [Matrix.diagonal_apply_ne _ hab]
  exact ((GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_meas.comp hd).comp measurable_snd).mul measurable_fst

theorem iwasawaIntegrand_eq_ite (F : GL (Fin r) 𝕜 → ℂ) (p : GL (Fin r) 𝕜 × (Fin r → 𝕜)) :
    inI F p.1 p.2 = if (∀ i, p.2 i ≠ 0) then F (D p) * ∏ i : Fin r, mp (p.2 i) (2 * i.val - r) else 0 :=
  GeneralLinearForms.Proofs₂.IwasawaIntegrandMeasurability.inI_eq_ite F p.1 p.2

theorem inI_mul₂ (F g : GL (Fin r) 𝕜 → ℂ) (p : GL (Fin r) 𝕜 × (Fin r → 𝕜)) :
    inI (fun h => F h * g h) p.1 p.2 = inI F p.1 p.2 * g (D p) := by
  rw [iwasawaIntegrand_eq_ite, iwasawaIntegrand_eq_ite]; split_ifs <;> ring

theorem measurable_inI_param {Z : Type} [MeasurableSpace Z] (F : GL (Fin r) 𝕜 × Z → ℂ) (hF : Measurable F) :
    Measurable fun q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × Z => inI (fun x => F (x, q.2)) q.1.1 q.1.2 := by
  have e : (fun q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × Z => inI (fun x => F (x, q.2)) q.1.1 q.1.2) =
      fun q => if (∀ i, q.1.2 i ≠ 0) then F (D q.1, q.2) * ∏ i : Fin r, mp (q.1.2 i) (2 * i.val - r) else 0 :=
    funext fun q => iwasawaIntegrand_eq_ite _ q.1
  rw [e]
  have hV : MeasurableSet {q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × Z | ∀ i, q.1.2 i ≠ 0} := by
    have : {q : (GL (Fin r) 𝕜 × (Fin r → 𝕜)) × Z | ∀ i, q.1.2 i ≠ 0} = ⋂ i, {q | q.1.2 i ≠ 0} := by ext q; simp
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    exact (measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)) measurable_const).compl
  refine Measurable.ite hV ?_ measurable_const
  refine (hF.comp ((D_meas.comp measurable_fst).prodMk measurable_snd)).mul ?_
  exact Finset.measurable_prod _ fun i _ => (GeneralLinearForms.Proofs₂.IwasawaIntegrandMeasurability.measurable_modulusPow _).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))

theorem measurable_inI_of_measurable (F : GL (Fin r) 𝕜 → ℂ) (hF : Measurable F) : Measurable fun p : GL (Fin r) 𝕜 × (Fin r → 𝕜) => inI F p.1 p.2 :=
  (measurable_inI_param (Z := Unit) (fun x => F x.1) (hF.comp measurable_fst)).comp (measurable_id.prodMk (measurable_const (a := ())))

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem ch0 (s : ℂ) (u : 𝕜ˣ) : ch (0, s) u = mp u.val s := by simp [ArchimedeanWhittaker.ch, mp]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem mp_add (x : 𝕜) (a b : ℂ) : mp x (a + b) = mp x a * mp x b := by simp [mp, add_mul, Complex.exp_add]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem md_pos (u : 𝕜ˣ) : 0 < md u.val := by unfold md; exact pow_pos (norm_pos_iff.2 u.ne_zero) _

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem chr (σ : ℝ) (u : 𝕜ˣ) : ch (0, (σ : ℂ)) u = ((md u.val ^ σ : ℝ) : ℂ) := by
  rw [ch0, mp, Real.rpow_def_of_pos (md_pos u), Complex.ofReal_exp]; push_cast; ring_nf

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem mp_s (x : GL (Fin r) 𝕜) (s c : ℂ) : mp x.val.det (s - c) = mp x.val.det (0 - c) * ch (0, s) (dt x) := by
  rw [ch0]; show _ = mp x.val.det (0 - c) * mp x.val.det s
  rw [← mp_add]; congr 1; ring

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem archZetaIntegrand_eq_zero_mul_quasiChar_det (h : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) :
    archZetaIntegrand h W W' s = fun x => archZetaIntegrand h W W' 0 x * ch (0, s) (dt x) := by
  funext x; unfold archZetaIntegrand; rw [mp_s]; ring

omit [BorelSpace 𝕜] in
theorem archDualZetaIntegrand_eq_zero_mul_quasiChar_det (μ : Measure 𝕜) (W : GL (Fin n) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) :
    archDualZetaIntegrand μ W W' s = fun x => archDualZetaIntegrand μ W W' 0 x * ch (0, s) (dt x) := by
  funext x; unfold archDualZetaIntegrand; rw [mp_s]; ring

theorem l_meas : Measurable fun p : GL (Fin r) 𝕜 × (Fin r → 𝕜) => dt (D p) := by
  have := GeneralLinearForms.Proofs₂.UnitsHaarMeasure.me (𝕜 := 𝕜)
  rw [← this.measurable_comp_iff]
  exact GeneralLinearForms.Proofs₂.RightTriangularIntegral.det_meas.comp D_meas

theorem mp_meas (c : ℂ) : Measurable fun x : GL (Fin r) 𝕜 => mp x.val.det c :=
  (GeneralLinearForms.Proofs₂.IwasawaIntegrandMeasurability.measurable_modulusPow c).comp GeneralLinearForms.Proofs₂.RightTriangularIntegral.det_meas

theorem ae_prod_unitary_fst {ν : Measure (GL (Fin r) 𝕜)} (hν : NuK ν) (π : Measure (Fin r → 𝕜)) [SFinite π] : ∀ᵐ p ∂ν.prod π, IsUnitaryGL p.1 :=
  Measure.quasiMeasurePreserving_fst.ae hν.2.1

theorem iwasawaIntegrable_of_majorant (μ : Measure 𝕜) [SigmaFinite μ] {ν : Measure (GL (Fin r) 𝕜)} (hν : NuK ν) (F : GL (Fin r) 𝕜 → ℂ) (hF : Measurable F)
    (G : GL (Fin r) 𝕜 × (Fin r → 𝕜) → ℝ) (hG : Integrable G (ν.prod (Measure.pi fun _ => μ)))
    (hb : ∀ p, IsUnitaryGL p.1 → ‖inI F p.1 p.2‖ ≤ G p) : INi μ ν F :=
  hG.mono' (measurable_inI_of_measurable F hF).aestronglyMeasurable ((ae_prod_unitary_fst hν _).mono fun p hp => hb p hp)

end GeneralLinearForms.Proofs₂.IwasawaIntegralWithKernel
