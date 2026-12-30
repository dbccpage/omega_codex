import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.ParsevalUnfolding
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Continuation.IntegralBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaConstantTermPole
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.ContinuationEqualRank
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (isIntegralAdele_mul decayWeight_nonneg₃ measurable_decayWeight logNorm_one₄)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdelicAnalysis.ArchimedeanFourierTransform → AdelicAnalysis.CongruenceIndicatorFourierTransform → ReductionTheory.St_mat → ReductionTheory.St_rep → ReductionTheory.ReductionTheoryDef3 →
    ReductionTheory.St_poi → ReductionTheory.St_sl → RankinSelbergIntegrals.MellinIntegralSlabBound → RankinSelbergIntegrals.St_dual → JacquetShalikaBound.ThetaSumIntegralSmallDeterminant := by
  intro hbas hbox hln hp hdif hftE hft hm hr hom hpoi hsl hmel hdual k _ _ _ m V _ _ _ v h0 hsm hs hv0
  have hb := hbas k
  have hl := hln k
  have hv : Continuous v := hsm.continuous
  obtain ⟨D, hD⟩ := hdif k
  obtain ⟨c, c0, hc⟩ := hft k m
  obtain ⟨N, Cd, hdu⟩ := hdual k m h0
  obtain ⟨cE, hE⟩ := hftE k m
  obtain ⟨hvh, hdec, -⟩ := hE V v hsm hs (vh v) (fun u => rfl)
  obtain ⟨Cv, hCv⟩ := hdec (N * m)
  obtain ⟨B, hB⟩ := hsl k m h0
  have Cv0 : 0 ≤ Cv := le_trans (by positivity) (hCv 0)
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = max Cd 0 := ⟨_, rfl⟩
  obtain ⟨b, hbb⟩ : ∃ b, b = ln D⁻¹ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = max C1 (c * Cv * C1 * Real.exp (-C1 * b)) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := hC1 ▸ le_max_right _ _
  have CC1 : C1 ≤ C := hC ▸ le_max_left _ _
  have CC2 : c * Cv * C1 * Real.exp (-C1 * b) ≤ C := hC ▸ le_max_right _ _
  have C0 : 0 ≤ C := C10.trans CC1
  refine ⟨C, c, c0, fun M L u hM hL => ?_⟩
  have hlm : Measurable (lnd : G k m → ℝ) := (hom k m).lnd.1.measurable
  have hM1 := hM.1
  have hM2 := hM.2.1
  have hDi : pinf (D⁻¹).val = 1 := by
    have : pinf D.val * pinf (D⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel]; simp
    rwa [hD.1, one_mul] at this
  have hM' : IsModulus₂ Set.univ (M * D⁻¹) :=
    ⟨by rw [Units.val_mul, map_mul, hM1, hDi, one_mul], by rw [Units.val_mul]; exact isIntegralAdele_mul hM2 hD.2.1, fun v hv => absurd trivial hv⟩
  have a0 : ln M ≤ 0 := ideleLogNorm_nonpos_of_integral hl M hM1 hM2
  have b0 : b ≤ 0 := hbb ▸ ideleLogNorm_nonpos_of_integral hl D⁻¹ hDi hD.2.1
  have lnM' : ln (M * D⁻¹) = ln M + b := hbb ▸ hl.mul _ _
  have E1 : Real.exp (m * ln M) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg a0)
  have hT := T_le hb hp c0.le hc D M hD hM1 L v hv hs N Cv hCv
  have K10 : 0 ≤ c * Real.exp (m * ln M) * ‖L‖ * Cv := by positivity
  have K0 : 0 ≤ C * ‖L‖ * Real.exp (-C * ln M) := by positivity
  have hSg : ∀ x : ℝ, x ≤ 0 → ∫⁻ g in {g | lnd g ∈ Set.Icc x (x + 1)}, ThetaMajorantSum N (M * D⁻¹) g ∂qm k m m ≤
      ENNReal.ofReal (Cd * Real.exp (x - Cd * ln (M * D⁻¹))) := fun x hx => hdu (M * D⁻¹) x hM' hx
  have mPs : Measurable fun g => DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ) := by
    refine Measurable.mul (Measurable.tsum fun ξ => T_meas hb hp hc D M hD hM1 L v hv hs hvh ξ.1) ?_
    exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp hlm.neg)
  obtain ⟨-, hJ2⟩ := hmel (G k m) (qm k m m) (fun g => DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ)) lnd _ mPs.aestronglyMeasurable hlm K0
    (fun x hx => (int_bd hb hlm M (M * D⁻¹) L v N _ K10 hT x _ (hSg x (by linarith))).trans (ENNReal.ofReal_le_ofReal (by
      rw [lnM']
      exact real_ineq c _ ‖L‖ Cv x Cd C1 (ln M) b C c0.le (Real.exp_pos _).le E1 (norm_nonneg _) Cv0 (hC1 ▸ le_max_left _ _)
        C10 a0 b0 CC1 CC2)))
  obtain ⟨-, -, -, hS, -⟩ := hB u (‖L‖ * ‖∫ x, v x‖) (L (∫ x, v x)) (L (∫ x, v x)).continuous.measurable
    (fun γ g hγ => by rw [L_int L v hv hs, L_int L v hv hs]; exact integral_congr_ae (ae_of_all _ fun x => (hL x).1 γ g hγ))
    (fun g => ((L (∫ x, v x)).norm_coe_le_norm g).trans (L.le_opNorm _))
    (fun y g => by
      rw [L_int L v hv hs, L_int L v hv hs, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => (hL x).2 y g))
  let Am : G k m → ℂ := fun g => if cut M (lastRow₄ g) then L (v (pinf ∘ lastRow₄ g)) g else 0
  have key : ∀ g, ThetaMajorantSum N (M * D⁻¹) g ≠ ⊤ →
      (∑' ξ : NonzeroVector k m, if cut M (ra ξ.1 ᵥ* g.val) then L (v (pinf ∘ (ra ξ.1 ᵥ* g.val))) g else 0) =
        Real.exp (-lnd g) * (T M L v g 0 + DualThetaSeries M L v g) := by
    intro g hg
    rw [← poisson hb hbox hm hr hpoi h0 M (M * D⁻¹) hM2 L v hv hs hv0 (fun x => (hL x).1) Am (fun _ => rfl) N _ hT g hg]
    exact tsum_congr fun ξ => (A_term hm hr h0 M L v (fun x => (hL x).1) Am (fun _ => rfl) g ξ).symm
  refine ⟨fun s => ∫ g in {g | lnd g < 0}, DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ) * exp (s * lnd g) ∂qm k m m,
    fun s h => (hJ2 s h).2, fun s hss => ?_⟩
  have hre : 0 < (s - 1).re := by simp; linarith
  have hae : ∀ᵐ g ∂(qm k m m).restrict {g | lnd g < 0},
      (∑' ξ : NonzeroVector k m, if cut M (ra ξ.1 ᵥ* g.val) then L (v (pinf ∘ (ra ξ.1 ᵥ* g.val))) g else 0) * exp (s * lnd g) =
        (c * Real.exp (m * ln M) : ℂ) * (L (∫ x, v x) g * exp ((s - 1) * lnd g)) +
          DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ) * exp (s * lnd g) := by
    refine (ae_fin hb N (M * D⁻¹) _ hSg).mono fun g hg => ?_
    have e1 : exp ((s - 1) * lnd g) = (Real.exp (-lnd g) : ℂ) * exp (s * lnd g) := by
      rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [key g hg, T_zero hb hp hc D M hD hM1 L v hv hs, e1]
    ring
  have I1 := ((hS (s - 1) hre).1.const_mul (c * Real.exp (m * ln M) : ℂ))
  have I2 := (hJ2 s (by linarith)).1
  refine ⟨(I1.add I2).congr (hae.mono fun g hg => hg.symm), ?_⟩
  rw [integral_congr_ae hae, integral_add I1 I2, integral_const_mul, (hS (s - 1) hre).2,
    show s - 1 - u * I = s - (1 + u * I) by ring]
  ring

end GeneralLinearForms.Proofs₂.JacquetShalikaConstantTermPole
