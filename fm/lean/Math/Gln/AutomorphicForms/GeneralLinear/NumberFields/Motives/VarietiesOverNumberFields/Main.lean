import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.RestrictionOfScalars

namespace GeneralLinearForms.Link
variable (K : Type) [Field K] [NumberField K]

theorem varietiesCompleteOver : AllVarietiesOver K HasCompletion := W.all W.s_res varietiesComplete K

theorem joinVarietiesOver_given (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinVarietiesOver K :=
  W.join W.s_res (joinVarieties_given H) K

end GeneralLinearForms.Link
