import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.FromSeriesLimit
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.KeyEstimate
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.ChoiceOfRankAndPrime
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.SupremumBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.ParahoricProjections.BraidRelations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.KirillovLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.HeckeEigenfunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.AndrianovFactorisation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.HeightsFirstSuccessiveMinimum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.RightConvolution
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.FourierCoefficients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.CoefficientOffShortLatticeVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergPoincareSeries.Kernel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LevelOneWhittaker
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.CentralWeight
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BumpFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BaseFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Support
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.WhittakerIntegrand
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.TruncatedWhittakerProperties
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HeckeAlgebras.SteinbergConverse.LowerBlockOperators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Limit
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.PointwiseBound

namespace GeneralLinearForms.Converse
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Steinberg

theorem thick_of (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (delta : St_delta k) (loc : Converse.St_locDelta k) (op : Converse.St_op k) : Converse.ConverseThickness k :=
  Converse.s_thick k (s_ht k) (s_kern k (steinbergHeckeEigenfunction_holds k)) delta loc (s_seed k) (s_zeta k) (steinbergWhittaker_of_cv_ser k (convolutionProperties_holds k) (s_ser k)) (s_V k (s_ser k) (convolutionProperties_holds k))
    (Converse.s_key k (s_base k) (s_same k (s_ht k)) op (s_bump k) (s_point k) (s_line k (s_ht k)) (s_ser k) (convolutionProperties_holds k) (s_ht k) (s_braid k))

theorem given [AdeleTopologyProperties ℚ] (pl : St_places) (delta : St_delta ℚ) (loc : Converse.St_locDelta ℚ) (op : Converse.St_op ℚ) : SupercuspidalConverseTheorem :=
  conv_of pl (thick_of ℚ delta loc op) (s_limit ℚ (s_ht ℚ) (s_ready ℚ (s_fac ℚ)))

end GeneralLinearForms.Converse
