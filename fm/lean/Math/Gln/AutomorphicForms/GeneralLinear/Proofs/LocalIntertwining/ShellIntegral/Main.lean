import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.ShellIntegral.CharacterIntegral
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SchwartzBruhat.Majorant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningGaussSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalIntertwining GeneralLinearForms.GammaMultiplicativity

theorem main : AdelicAnalysis.St_bas → LocalZetaFunction.ScaledCharacterConductor → ReductionTheory.St_mat → GodementJacquet.AdicCompletionProperMeasure → LocalZetaFunction.LocallyConstantOfHasLevel → LocalZetaFunction.CongruenceSubgroupConjugate → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → NumberFieldPlaces.St_q1 → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_nu → LocalZetaFunction.UnipotentSubgroupsCompact → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalWhittakerFunctionProperties → FamilyWhittakerIsLaurentPolynomial → ReductionTheory.ReductionTheoryDef3 → AdditiveCharacterTrivialNearZero → AdditiveCharacterSphereIntegral := by
  intro hbas hchrc _ hlcF _ _ _ hpsi hq1 _ _ _ _ _ _ _ _ _ _ k _ _ v c μ _ hM1 hc
  have B := hbas k
  have pr : ProperSpace (v.adicCompletion k) := (hlcF k v).1
  obtain ⟨ρ, hχ⟩ := hchrc k v c hc
  have hq : (1 : ℝ) < q v := by linarith [(hq1 k).1 v]
  have H : Hy μ (q v) (fun x : v.adicCompletion k => psi (algebraMap k _ c * ev v x)) ρ :=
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
  exact pure H

end GeneralLinearForms.Proofs₂.LocalIntertwiningGaussSum
