import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.RankTwo.Derivatives

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankTwoWhittakerFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittaker.St_lam → JacquetFunctionals.ExponentListShiftRules → JacquetFunctionals.St_k1 → JacquetFunctionals.LieDerivativeRules → JacquetFunctionals.ChainRuleAlongCurve → JacquetFunctionals.InducedSpaceStability → JacquetFunctionals.WhittakerTypeLieAction → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → OneBlockWhittakerFourierIntegral := by
  intro hlam hlst k1 _ k1c k1d htyp hch μ hSD x f hf o τ _ hint
  have hv := sd_vol μ hSD
  subst hv
  generalize max x.1.natAbs 1 = k at hint ⊢
  have hl := hlam ℝ volume 2 1 hSD one_ne_zero
  have hT : TpL 1 (NormalisedPrincipalSeries (pr x)) (lam (n := 2) volume (1 : ℝ) (pr x)) := (htyp ℝ 2 1 (pr x) _ (ctk hlst hl _)).1 (hl.typ (pr x))
  let F : GL (Fin 2) ℝ → ℂ := fun z => f (z * (dg ![τ, 1] * o))
  let fo : GL (Fin 2) ℝ → ℂ := fun z => f (z * o)
  have hF : F ∈ NormalisedPrincipalSeries (pr x) := (k1d ℝ 2 (pr x) f f hf hf).2.2.2.2 _
  have hfo : fo ∈ NormalisedPrincipalSeries (pr x) := (k1d ℝ 2 (pr x) f f hf hf).2.2.2.2 _
  let φ : ℝ → ℂ := fun y => fo (wl 2 * nn y)
  have hφ : (fun y : ℝ => f (wl 2 * nN (fun _ => y) * o)) = φ := rfl
  rw [hφ] at hint ⊢
  let c : ℂ := ch ((pr x).getD 1 0) τ * mp τ.val (-1 / 2)
  have hFc : ∀ y, F (wl 2 * nn y) = c * φ (τ.val⁻¹ * y) := fun y => by
    show f (wl 2 * nn y * (dg ![τ, 1] * o)) = _
    rw [conj_id, hf.2 1 ![1, τ] _ unipotent_one_two, pref hch]
  have hφk : ∀ y, ((li E)^[k] F) (wl 2 * nn y) = c * (τ.val⁻¹ ^ k • iteratedDeriv k φ (τ.val⁻¹ * y)) := fun y => by
    have h1 := congrFun (iteratedDeriv_weyl_mul_unipotent k1 k1c hF.1 k) y
    have h2 : (fun u => F (wl 2 * nn u)) = fun u => c * (fun v => φ (τ.val⁻¹ * v)) u := funext hFc
    rw [← h1, h2, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_smul (cd k1 k1c hfo.1 k)]
  let g : ℝ → ℂ := fun y => iteratedDeriv k φ y * exp (-(2 * Real.pi * I * τ.val * y))
  have hg : Integrable g := by
    refine hint.mono (hint.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun y => ?_)
    show ‖iteratedDeriv k φ y * exp (-(2 * Real.pi * I * τ.val * y))‖ ≤ _
    rw [norm_mul, Complex.norm_exp]
    simp
  have hH : ∀ y, ((li E)^[k] F) (wl 2 * nn y) * ek (-(1 * sup 0 (nn y))) = (c * ((τ.val⁻¹ ^ k : ℝ) : ℂ)) * g (τ.val⁻¹ * y) := fun y => by
    rw [hφk, sup_nn, ek_neg_real_eq_exp]
    show _ = c * ((τ.val⁻¹ ^ k : ℝ) : ℂ) * (iteratedDeriv k φ (τ.val⁻¹ * y) * exp (-(2 * Real.pi * I * τ.val * ((τ.val⁻¹ * y : ℝ) : ℂ))))
    have e : (2 * Real.pi * I * τ.val * ((τ.val⁻¹ * y : ℝ) : ℂ)) = 2 * Real.pi * I * y := by
      have : (τ.val : ℂ) ≠ 0 := by exact_mod_cast τ.ne_zero
      push_cast; field_simp
    rw [e, Complex.real_smul]; ring
  have hint' : Integrable (fun z : T2 → ℝ => ((li E)^[k] F) (wl 2 * nN z) * ek (-(1 * sup 0 (nN z)))) (Measure.pi fun _ => volume) := by
    refine integrable_pi_T2_of_integrable_const _ _ ?_
    have : (fun y : ℝ => ((li E)^[k] F) (wl 2 * nN (fun _ => y)) * ek (-(1 * sup 0 (nN fun _ => y)))) = fun y => (c * ((τ.val⁻¹ ^ k : ℝ) : ℂ)) * g (τ.val⁻¹ * y) :=
      funext hH
    rw [this]
    exact (hg.comp_mul_left' (inv_ne_zero τ.ne_zero)).const_mul _
  have e1 := hl.int (pr x) _ (iterate_lieDeriv_mem_induced k1d hF k) hint'
  have e2 : UnipotentIntegral₂ volume (fun y : GL (Fin 2) ℝ => ((li E)^[k] F) (wl 2 * y) * ek (-(1 * sup 0 y))) = (c * ((τ.val⁻¹ ^ k : ℝ) : ℂ)) * ((|τ.val| : ℝ) : ℂ) * ∫ y, g y := by
    unfold UnipotentIntegral₂
    rw [int_T2]
    have : (fun y : ℝ => ((li E)^[k] F) (wl 2 * nN (fun _ => y)) * ek (-(1 * sup 0 (nN fun _ => y)))) = fun y => (c * ((τ.val⁻¹ ^ k : ℝ) : ℂ)) * g (τ.val⁻¹ * y) :=
      funext hH
    rw [this, integral_const_mul, Measure.integral_comp_inv_mul_left, Complex.real_smul]; ring
  have e3 : Wf volume 1 (pr x) f (dg ![τ, 1] * o) = lam volume 1 (pr x) F := rfl
  have e4 : (2 * Real.pi * I * τ.val) ^ k * lam volume 1 (pr x) F = (τ.val : ℂ) ^ k * lam volume 1 (pr x) ((li E)^[k] F) := by
    rw [functional_iterate_lieDeriv k1d _ hT hF k, mul_pow]; ring
  rw [e3, e4, e1, e2, ← mp_half]
  have ht : ((τ.val⁻¹ ^ k : ℝ) : ℂ) * (τ.val : ℂ) ^ k = 1 := by
    have : (τ.val : ℂ) ≠ 0 := by exact_mod_cast τ.ne_zero
    push_cast; rw [← mul_pow, inv_mul_cancel₀ this, one_pow]
  show (τ.val : ℂ) ^ k * (c * ((τ.val⁻¹ ^ k : ℝ) : ℂ) * ((|τ.val| : ℝ) : ℂ) * (∫ y, g y)) = ch ((pr x).getD 1 0) τ * (mp τ.val (-1 / 2) * ((|τ.val| : ℝ) : ℂ)) * ∫ y, g y
  have hc : c = ch ((pr x).getD 1 0) τ * mp τ.val (-1 / 2) := rfl
  rw [← mul_assoc (ch ((pr x).getD 1 0) τ), ← hc]
  linear_combination (c * ((|τ.val| : ℝ) : ℂ) * ∫ y, g y) * ht

end GeneralLinearForms.Proofs₂.RankTwoWhittakerFormula
