import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Automorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.CohomologyRepresentation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.AbsoluteCover
import Gln.GaussianModel.Varieties.Main

namespace GeneralLinearForms.Link

theorem V.holds : V.Core := V.core V.s_ground GaussianVarieties.holds

theorem varietiesComplete : AllVarieties HasCompletion := V.completions V.holds

theorem joinVarieties_given (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinVarieties := joinVarieties_of V.holds H

end GeneralLinearForms.Link
