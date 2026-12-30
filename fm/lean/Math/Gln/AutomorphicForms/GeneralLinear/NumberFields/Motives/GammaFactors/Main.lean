import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.GammaFactors.HodgeFactors
import Gln.GaussianModel.Arakelov.Hodge.Main

theorem GeneralLinearForms.Link.hodgeFactors : GeneralLinearForms.Link.HodgeFactors :=
  VH.hodgeFactors_of fun h => have : Arakelov.Plain := ⟨h⟩; ⟨_, _, _, GaussianVarieties.Count.theorem2, Arakelov.Hodge.theoremC⟩
