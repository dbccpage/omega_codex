import Gln.AutomorphicForms.GeneralLinear.Proofs.UniformDecay.IntegralBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UniformDecayContinuation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.UniformDecay
open GeneralLinearForms.Proofs₂.ContinuationEqualRank
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant (isIntegralAdele_mul decayWeight_nonneg₃ measurable_decayWeight logNorm_one₄)

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_psi → AdelicAnalysis.St_dif → AdelicAnalysis.ArchimedeanFourierTransform → AdelicAnalysis.CongruenceIndicatorFourierTransform → ReductionTheory.St_mat → ReductionTheory.St_rep → ReductionTheory.ReductionTheoryDef3 →
    ReductionTheory.St_poi → ReductionTheory.St_sl → RankinSelbergIntegrals.UnfoldingAlongTower → RankinSelbergIntegrals.MellinIntegralSlabBound → RankinSelbergIntegrals.St_dual → UnfoldedIntegralContinuation := by
  intro hbas hbox hln hp hdif hftE hft hm hr hom hpoi hsl hupc hmel hdual k _ _ _ m V _ _ _ v M L u A h0 hsm hs hv0 hM hL hDk
    tow gall hA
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
  have hlmul : ∀ g h : G k m, lnd (g * h) = lnd g + lnd h := (hom k m).lnd.2.1
  have hJd : Differentiable ℂ fun s : ℂ => ∫ g in {g | lnd g < 0}, DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ) * exp (s * lnd g) ∂qm k m m := by
    intro s
    obtain ⟨n, hn⟩ : ∃ n : ℕ, -s.re < n := exists_nat_gt _
    obtain ⟨K, K0', hK⟩ := term_dec hb hl hp (hm (Ad k) m) hlmul c0.le hc D M hD hM1 L v hv hs u (fun x => (hL x).2) hDk hdec n N
    have mF : Measurable fun g => DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ) * (Real.exp (-(n * lnd g)) : ℂ) :=
      mPs.mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (hlm.const_mul _).neg))
    have KK : 0 ≤ K * |Cd| * Real.exp (-Cd * ln (M * D⁻¹)) := by positivity
    have rin : ∀ x : ℝ, K * Real.exp (-x) * (Cd * Real.exp (x - Cd * ln (M * D⁻¹))) ≤ K * |Cd| * Real.exp (-Cd * ln (M * D⁻¹)) := by
      intro x
      have e : Real.exp (-x) * Real.exp (x - Cd * ln (M * D⁻¹)) = Real.exp (-Cd * ln (M * D⁻¹)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc K * Real.exp (-x) * (Cd * Real.exp (x - Cd * ln (M * D⁻¹))) =
            K * Cd * (Real.exp (-x) * Real.exp (x - Cd * ln (M * D⁻¹))) := by ring
        _ = K * Cd * Real.exp (-Cd * ln (M * D⁻¹)) := by rw [e]
        _ ≤ _ := by gcongr; exact le_abs_self Cd
    obtain ⟨hG, -⟩ := hmel (G k m) (qm k m m) _ lnd _ mF.aestronglyMeasurable hlm KK (fun x hx =>
      (lintegral_Ps_mul_exp_lnd_le hb hlm M (M * D⁻¹) L v n N K K0' hK x _ (hSg x (by linarith))).trans (ENNReal.ofReal_le_ofReal (rin x)))
    obtain ⟨Gf, hGf⟩ : ∃ Gf : ℂ → ℂ, Gf = fun t : ℂ => ∫ g in {g | lnd g < 0}, DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ) *
        (Real.exp (-(n * lnd g)) : ℂ) * exp (t * lnd g) ∂qm k m m := ⟨_, rfl⟩
    rw [← hGf] at hG
    have eq : (fun s : ℂ => ∫ g in {g | lnd g < 0}, DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ) * exp (s * lnd g) ∂qm k m m) =
        fun t => Gf (t + n) := by
      funext t
      rw [hGf]
      refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp only
      rw [mul_assoc (DualThetaSeries M L v g * _)]
      congr 1
      rw [ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hre : (s + n) ∈ {s : ℂ | 0 < s.re} := by
      show 0 < (s + n).re
      simp only [add_re, natCast_re]
      linarith
    rw [eq]
    exact (hG.differentiableAt (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hre)).comp s
      (differentiableAt_id.add_const (n : ℂ))
  obtain ⟨hper, -, -, hS, -⟩ := hB u (‖L‖ * ‖∫ x, v x‖) (L (∫ x, v x)) (L (∫ x, v x)).continuous.measurable
    (fun γ g hγ => by rw [L_int L v hv hs, L_int L v hv hs]; exact integral_congr_ae (ae_of_all _ fun x => (hL x).1 γ g hγ))
    (fun g => ((L (∫ x, v x)).norm_coe_le_norm g).trans (L.le_opNorm _))
    (fun y g => by
      rw [L_int L v hv hs, L_int L v hv hs, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => (hL x).2 y g))
  refine ⟨_, c * Real.exp (m * ln M) * per u (L (∫ x, v x)), hJd, fun s hss => ?_⟩
  beta_reduce
  have hs' : (m : ℝ) < s.re := by simpa using hss
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h0
  have hre : 0 < (s - 1).re := by simp; linarith
  have rel : Rel m le_rfl (fun g => ∑' ξ : NonzeroVector k m, A (m - 1) (rat (up le_rfl (rep ξ.1)) * g)) (A (m - 1)) :=
    fun g hg => hg.of_norm.hasSum
  rw [hupc k m A _ s h0 tow gall rel hs']
  have e : ∫ g in {g | lnd g < 0}, (∑' ξ : NonzeroVector k m, A (m - 1) (rat (up le_rfl (rep ξ.1)) * g)) * exp (s * lnd g) ∂qm k m m =
      ∫ g in {g | lnd g < 0}, ((c * Real.exp (m * ln M) : ℂ) * (L (∫ x, v x) g * exp ((s - 1) * lnd g)) +
        DualThetaSeries M L v g * (Real.exp (-lnd g) : ℂ) * exp (s * lnd g)) ∂qm k m m := by
    refine integral_congr_ae ((ae_fin hb N (M * D⁻¹) _ hSg).mono fun g hg => ?_)
    have e1 : exp ((s - 1) * lnd g) = (Real.exp (-lnd g) : ℂ) * exp (s * lnd g) := by
      rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    simp only
    rw [poisson hb hbox hm hr hpoi h0 M (M * D⁻¹) hM2 L v hv hs hv0 (fun x => (hL x).1) (A (m - 1)) hA N _ hT g hg,
      T_zero hb hp hc D M hD hM1 L v hv hs, e1]
    ring
  rw [e, integral_add ((hS (s - 1) hre).1.const_mul _) (hJ2 s (by linarith)).1, integral_const_mul, (hS (s - 1) hre).2,
    show s - 1 - u * I = s - (1 + u * I) by ring]
  ring

end GeneralLinearForms.Proofs₂.UniformDecayContinuation
