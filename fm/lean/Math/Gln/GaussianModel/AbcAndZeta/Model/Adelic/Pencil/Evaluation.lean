import Gln.ForMathlib.ValuedLattice.RealFiltration.Map
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Degree.SubspaceHeight

import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.HarderNarasimhan

open NumberField ValuedModule RankModule ParabolicBundle RealFiltration

variable {K ι : Type} [Field K] {M : RankModule K}

structure ParabolicBundle.ParabolicStructure.HasIntegralMarkedPointsAvoiding
    (D : ParabolicStructure M ι)
    (𝒟 : M.toValuedModule.SubspaceFamily) (a : ι → OnePoint (𝓞 K)) (s Q : 𝓞 K) : Prop where
  stepsIn : ∀ v, (D.weightedFlag v).StepsIn (𝒟 Unit)
  markedPoint_eq : ∀ v, D.markedPoint v = (a v).map (algebraMap (𝓞 K) K)
  isCoprime : IsCoprime s Q
  ne_zero : Q ≠ 0
  notMem : ((s / Q : K) : OnePoint K) ∉ Set.range D.markedPoint
