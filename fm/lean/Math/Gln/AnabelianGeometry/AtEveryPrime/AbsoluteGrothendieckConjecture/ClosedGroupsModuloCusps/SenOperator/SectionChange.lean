import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.SectionChange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.TwistedVectors
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.SenMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.CocycleTwists
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.FunctionJets
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.Main

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime AbsoluteGrothendieck.OpenSubgroupModule.Sec AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (form chi toV dZ)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField WtF acZ zA)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.W71.Sn (mvSeriesVanishesToOrder Z_coeff_eq mvSeriesVanishesToOrder_mul_left formalSeriesExp vectorAction_smul formalSeriesExp_mul_formalSeriesExp_neg)
open scoped MvPowerSeries.WithPiTopology
variable (p)

theorem senOperatorOnJetEigenvectors_holds_atEveryPrime : SenOperatorOnJetEigenvectorsAtEveryPrime p := by
  intro hp d e act c up hHT H y a hH hy t u hl
  obtain ⟨N, hL, -, -, -, hE⟩ := exists_idempotent_latticeMatrix_of_hodgeTate_atEveryPrime hp hHT
  obtain ⟨b, a', a0, hb, hα⟩ := exists_deriv_cocycleTwist_log_eq_sum_atEveryPrime hHT hL hH hy hl
  refine ⟨a0, fun R U T hB H' v w k hH' hv r I hI => ?_⟩
  obtain ⟨G, hG, hle, hGH, hS⟩ := b0_sen_atEveryPrime hB hL hE hH'
  have hg := hasCyclotomicDeriv_smul (hasCyclotomicDeriv_cyclotomic_zpow (p := p) w) (hasCyclotomicDeriv_const (p := p) v)
  rw [one_smul, smul_zero, add_zero] at hg
  have h1 := senOperator_sub_deriv_vanishes_on_jets_atEveryPrime hS k (hasCyclotomicDeriv_smul (hasCyclotomicDeriv_twisted_exp_logForm (hb G hG hle)) hg) hG (fun σ hσ l => by
    have h2 : mvSeriesVanishesToOrder k (C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) * (MvPowerSeries.map (rankOneBaseCp p).ι (th p (y σ)) * v l) -
        semilinearVectorAction₂ p (restrictToOpenSubgroup act G hG hle) U σ v l) := fun J hJ => by
      rw [map_sub, coeff_C_mul, res_actV hσ, hv σ (hGH hσ) l J hJ, ← sc_iota]
      exact sub_self _
    have h3 := mvSeriesVanishesToOrder_mul_left k (semilinearSeriesAction₂ p (restrictToOpenSubgroup act G hG hle) σ (formalSeriesExp (lg p b))) _ h2
    rw [vectorAction_smul]
    simp only [Pi.smul_apply, smul_eq_mul, smul_eq_C_mul]
    convert h3 using 1
    ring) r
  have h4 := mvSeriesVanishesToOrder_mul_left k (formalSeriesExp (-lg p b)) _ h1
  have h5 := formalSeriesExp_mul_formalSeriesExp_neg (constantCoeff_logForm (p := p) b)
  have e : lg p (a' - Matrix.vecMul b N) = lg p a' - lg p (Matrix.vecMul b N) := map_sub (logFormLinear p _) _ _
  refine Z_coeff_eq k ?_ hI
  rw [add_assoc (C (w : ℂ_[p])), ← hα, e, ← hE t u hl]
  simp only [SenOperatorOnVectors, Matrix.mulVec_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul, eulerDerivation_mul,
    senDerivation_exp (constantCoeff_logForm b), senDerivation_logForm, smul_eq_C_mul] at h4
  convert h4 using 1
  linear_combination (-(LogarithmicVectorField p N (v r) + T.mulVec v r -
    (C (w : ℂ_[p]) + (lg p a' - lg p (Matrix.vecMul b N))) * v r)) * h5

theorem senSectionChangeOnKoszulVectors_holds_atEveryPrime : SenSectionChangeOnKoszulVectorsAtEveryPrime p := by
  intro hp d e R act c up U T U' T' hB hB' H δ y a hH h1 h2 hy t u hl
  obtain ⟨N, hL, -, -, -, hE⟩ := exists_idempotent_latticeMatrix_of_hodgeTate_atEveryPrime hp hB.1
  obtain ⟨b, a', a0, hb, hα⟩ := exists_deriv_cocycleTwist_log_eq_sum_atEveryPrime hB.1 hL hH hy hl
  obtain ⟨G, hG, hle, hGH, hS⟩ := b0_sen_atEveryPrime hB hL hE hH
  obtain ⟨G', hG', hle', hGG, hS'⟩ := b0_sen_atEveryPrime hB' hL hE hG
  have hS2 : SenAtEveryPrime p (restrictToOpenSubgroup act G' hG' hle') N U T := AbsoluteGrothendieck.OpenSubgroupModule.SenAtEveryPrime.sen_res (act := restrictToOpenSubgroup act G hG hle) (hG := hG') (hle := hGG) hS
  refine ⟨a0, fun v hv hδ i => ?_⟩
  have h := sen_mulVec_cocycle_twist_atEveryPrime hS2 (hb G' hG' hle') hG' U' T' δ hS' hδ
    (fun σ hσ m => by rw [omv_restrictToOpenSubgroup U hσ, restrictToOpenSubgroup_sub hσ]; exact h1 σ (hGH (hGG hσ)) m)
    (fun σ hσ m hm => by rw [omv_restrictToOpenSubgroup U hσ, omv_restrictToOpenSubgroup U' hσ]; exact h2 σ (hGH (hGG hσ)) m hm) v
    (by simpa only [map_sub, map_one] using hv)
  rw [h, hα]
  rfl

theorem senEigenvalueOfCoboundaryTwist_holds_atEveryPrime : SenEigenvalueOfCoboundaryTwistAtEveryPrime p := b0_eig_of_atEveryPrime AbsoluteGrothendieck.W71.Sn.restrictionToSigmaRingHom_of_jets (senOperatorOnJetEigenvectors_holds_atEveryPrime p)

theorem senSectionChange_holds_atEveryPrime : SenSectionChangeOnKernelAtEveryPrime p := b0_sec_of_atEveryPrime AbsoluteGrothendieck.W71.Sn.restrictionToSigmaRingHom_of_jets (senSectionChangeOnKoszulVectors_holds_atEveryPrime p)

theorem jetsOfFunctions_holds_atEveryPrime : JetsOfFunctionsAtEveryPrime p := AbsoluteGrothendieck.W71.Sn.function_jets_eigenvalue_of_pure_weight_atEveryPrime

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
