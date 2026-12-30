import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.HeckeSeriesDefs

namespace GeneralLinearForms.EigenvectorFromZeros

structure AdelicBasicFacts : Prop where
  q1 : NumberFieldPlaces.St_q1
  adl : AdelicAnalysis.AdelesLocallyCompact
  bas : AdelicAnalysis.St_bas
  box : AdelicAnalysis.St_box
  cmp : AdelicAnalysis.St_cmp
  sa : AdelicAnalysis.St_sa
  mu : AdelicAnalysis.St_mu
  ln : AdelicAnalysis.AllIdeleLogNormProperties
  cpt : AdelicAnalysis.St_cpt
  scal : AdelicAnalysis.St_scal
  psi : AdelicAnalysis.St_psi
  dif : AdelicAnalysis.St_dif
  avg : AdelicAnalysis.St_avg
  cusp : AdelicAnalysis.St_cusp
  mat : ReductionTheory.St_mat
  fd : ReductionTheory.St_fd
  qm : ReductionTheory.ReductionTheoryDef4
  trans : ReductionTheory.St_trans
  unfolding₅ : ReductionTheory.St_unf
  unimodular₂ : ReductionTheory.ReductionTheoryDef5
  right : ReductionTheory.St_right
  uni : ReductionTheory.St_uni
  av : ReductionTheory.ReductionTheoryDef1
  mod : ReductionTheory.St_mod
  cos : SymmetricFunctions.St_cos
  iwasawaStatement : SymmetricFunctions.LocalIwasawaDecomposition₃
  co1 : MirabolicExpansion.St_co1
  co2 : MirabolicExpansion.St_co2
  co3 : MirabolicExpansion.CoefficientColumnMeanZero
  co4 : MirabolicExpansion.CoefficientFourierRelation
  co5 : MirabolicExpansion.CoefficientSatakeParameters
  hcm : ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute
  weakApproximation₄ : ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation
  pure : ConverseTheoremPreliminaries.St_pure
  wl : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules
  band : GodementJacquet.BandVolumeFinite
  ht : GodementJacquet.St_ht
  ht2 : GodementJacquet.St_ht2
  kk : GodementJacquet.AdelicIwasawaDecomposition₃
def AdelicBasicFactsHold : Prop := AdelicBasicFacts

end GeneralLinearForms.EigenvectorFromZeros
