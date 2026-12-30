import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.DownwardInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Continuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.TrivialGroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.StepAverage
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.Conjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.Invariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.UniqueRepresentatives
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.UnipotentMeasure.InductionStep
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.QuotientMeasure.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.QuotientMeasure.FundamentalDomain

namespace GeneralLinearForms.Proofs₂.AdelicUnipotentMeasure
open GeneralLinearForms.ReductionTheory

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_sa → AdelicAnalysis.St_mu → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_scal → AdelicAnalysis.St_avg → St_mat → ReductionTheoryDef3 → St_lin →
    St_uni := by
  intro hbas _ hsa hmu hln _ havg hm hom hlin
  have hc : St_cont := GeneralLinearForms.Proofs₂.MatrixMapContinuity.main hm
  have hA : ColumnStepIteratedIntegral := GeneralLinearForms.Proofs₂.UnipotentMeasureStepAverage.main hbas hsa hmu havg hm hom hc
  have hC : ColumnStepConjugationModuli := GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation.main hln havg hm hom hlin hc
  have hL : ColumnStepTranslationInvariance := GeneralLinearForms.Proofs₂.UnipotentMeasureInvariance.main hln havg hm hom hc hA
  have hU : ColumnStepFundamentalDomain := GeneralLinearForms.Proofs₂.UnipotentUniqueRepresentatives.main hsa hm
  have hqm : ReductionTheoryDef4 := GeneralLinearForms.Proofs₂.AdelicQuotientMeasure.main hsa hm GeneralLinearForms.Proofs₂.QuotientFundamentalDomain.main
  have hS : ColumnMeasureInductionStep := GeneralLinearForms.Proofs₂.UnipotentMeasureInductionStep.main hm hqm hc hA hC hL hU
  exact glue hln hm (GeneralLinearForms.Proofs₂.UnipotentMeasureTrivialGroup.main hm) hA hS

end GeneralLinearForms.Proofs₂.AdelicUnipotentMeasure
