import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.UnramifiedPrincipalSeries
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.ShellIntegral.CharacterIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SchwartzBruhat.Majorant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningShellIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalIntertwining GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.SphericalVectors GeneralLinearForms.Proofs₂.LocalIntertwiningGaussSum

section
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
variable {μ : Measure K} [μ.IsAddHaarMeasure] {Q : ℝ} {χ : K → ℂ} {ρ : ℝ}

theorem pure' (H : Hy μ Q χ ρ) (d : ℤ) (hd : ∀ l : ℤ, Q ^ (-l) ≤ ρ ↔ d ≤ l) (l : ℤ) : ∫ y in NormShell₂ K Q l, conj (χ y⁻¹) * ((‖y‖⁻¹ : ℝ) : ℂ) ∂μ =
    if d ≤ l then 1 - 1 / (Q : ℂ) else if l + 1 = d then -1 / (Q : ℂ) else 0 := by
  have e : ∫ y in NormShell₂ K Q l, conj (χ y⁻¹) * ((‖y‖⁻¹ : ℝ) : ℂ) ∂μ = ∫ y in NormShell₂ K Q l, conj (χ y⁻¹) * ((Q ^ (-l) : ℝ) : ℂ) ∂μ :=
    setIntegral_congr_fun (sl_meas Q l) fun y hy => by
      rw [show ‖y‖ = Q ^ l from hy, _root_.zpow_neg]
  rw [e, integral_mul_const]
  have sw := fubini_integral_shell_conj_char_inv H d hd l
  rw [Complex.real_smul, Complex.real_smul, zpow_zero, one_mul] at sw
  have ha : (((1 - Q⁻¹ : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 (inv_lt_one_of_one_lt₀ H.Q1)).ne'
  have hI : ∫ y in NormShell₂ K Q l, conj (χ y⁻¹) ∂μ = ((Q ^ l : ℝ) : ℂ) * ((if d ≤ l then 1 else 0) - ((Q⁻¹ : ℝ) : ℂ) * (if d ≤ l + 1 then 1 else 0)) := by
    apply mul_left_cancel₀ ha
    rw [sw, Complex.ofReal_mul]; ring
  rw [hI, mul_right_comm, ← Complex.ofReal_mul, ← zpow_add₀ H.Q0.ne', add_neg_cancel, zpow_zero, Complex.ofReal_one, one_mul]
  by_cases h1 : d ≤ l
  · rw [if_pos h1, if_pos h1, if_pos (by omega : d ≤ l + 1)]; simp
  · by_cases h2 : l + 1 = d
    · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2.ge]; simp [neg_div]
    · rw [if_neg h1, if_neg h1, if_neg h2, if_neg (by omega : ¬ d ≤ l + 1)]; simp
end

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalIntertwining.LocalWhittakerFunctionProperties → LocalIntertwining.FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → GammaMultiplicativity.AdditiveCharacterTrivialNearZero → UnramifiedLocalAdditiveCharacter → UnramifiedGaussShellIntegrals := by
  intro hbas _ _ hlcF _ _ _ hpsi hq1 _ _ _ _ _ _ _ _ _ _ hch k _ _ v c μ _ hM1 hc
  have B := hbas k
  have pr : ProperSpace (v.adicCompletion k) := (hlcF k v).1
  have hχ := hch k v c hc
  have hq : (1 : ℝ) < q v := by linarith [(hq1 k).1 v]
  have H : Hy μ (q v) (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) 1 :=
    { Q1 := hq
      sc := ((hlcF k v).2.2 μ inferInstance).2.1
      ul := fun x y => ((B.nrm v x).2.2 y).2
      val := fun x hx => by
        have h0 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
        exact ⟨-(-(WithZero.log (Valued.v x))), ((B.nrm v x).2.1 _).1 (by rw [neg_neg, WithZero.exp_log h0])⟩
      ex := fun j => by
        obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SchwartzBruhatMajorant.exUnif v
        have e : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := ((B.nrm v ϖ.val).2.1 1).1 hϖ
        refine ⟨(ϖ ^ (-j)).val, ?_⟩
        rw [Units.val_zpow_eq_zpow_val, norm_zpow, e, ← _root_.zpow_mul]; congr 1; ring
      m1 := hM1
      cont := (hpsi k).2.2.1.comp (continuous_const.mul (B.cont.2.2 v).2)
      nrm := fun x => (hpsi k).2.1 _
      pos := hχ.pos
      add := hχ.add
      one := hχ.one
      non := hχ.non }
  exact pure' H 0 fun l => by
    rw [← zpow_zero (q v : ℝ), zpow_le_zpow_iff_right₀ hq]; omega

end GeneralLinearForms.Proofs₂.IntertwiningShellIntegrals
