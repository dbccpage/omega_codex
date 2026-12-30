import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LieAlgebraAction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.SobolevNorms
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.KirillovConstruction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.ArchimedeanNewvectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.FourierWhittakerLowerBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.HeightsOfRationalPoints
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.PartialCoefficientDecay
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.SlabMellinTransform
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Unfolding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.BoundOnDisc
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.SecondGrowthBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.ArchimedeanShift
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.ThirdGrowthBound

namespace GeneralLinearForms.Growth
variable (k : Type) [Field k] [NumberField k] [GeneralLinearForms.RankinSelbergDefinitions.AdeleTopologyProperties k]

theorem given (row : St_row k) (loc : St_loc k) : ConductorGrowthTheorem k :=
  have li := s_lie k
  have nb := sobolevNormRules_holds k li
  have co := s_cond k li
  have sy := s_sym k li
  have bu := s_bump k li nb
  have a := s_a co (s_shift k)
  have b := s_b k co (s_disc k co sy (s_space k co sy) li nb bu (s_best k li nb bu row) (s_all k li nb) (s_omega k li nb (s_count k))
    (slabMellinBound_of_decay k (s_decay k li nb)) loc (unfolding_eulerProduct_holds k))
  ⟨co, s_shift k, a, b, s_c co (s_shift k) a b⟩

end GeneralLinearForms.Growth
