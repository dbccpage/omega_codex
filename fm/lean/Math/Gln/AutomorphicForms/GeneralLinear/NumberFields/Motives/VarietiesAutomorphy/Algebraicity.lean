import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.CohomologyParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.WeightsCompatibleSystems
import Gln.GaussianModel.Cohomology.Weil.Zeta
import Gln.GaussianModel.FiniteCovers.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Main

namespace GeneralLinearForms.Link

theorem varietiesAreAlgebraic : VarietiesAreAlgebraic := varietiesAreAlgebraic_of varietiesAreParameters GaussianCohomology.Weil.riemannHypothesis FiniteCoverTheory.Main.integral

theorem joinVarietiesWeight : JoinVarietiesWeight :=
  joinVarietiesWeight_of varietiesAreParameters GaussianCohomology.Weil.riemannHypothesis FiniteCoverTheory.Main.integral fun _ _ _ _ _ f h a => by apply FormsAsCovers.Summit.Main.geometry <;> assumption

theorem joinVarietiesPotential : JoinVarietiesPotential :=
  joinVarietiesPotential_of varietiesAreParameters GaussianCohomology.Weil.riemannHypothesis FiniteCoverTheory.Main.integral fun _ _ _ _ _ f h a => by apply FormsAsCovers.Summit.Main.geometry <;> assumption

end GeneralLinearForms.Link
