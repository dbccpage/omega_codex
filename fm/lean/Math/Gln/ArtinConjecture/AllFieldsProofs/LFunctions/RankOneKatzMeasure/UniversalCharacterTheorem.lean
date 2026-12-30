import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Reduction
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.TrivialSequence
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Pole
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.LimitArtinFormalism
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.FunctionalEquation
set_option autoImplicit false

namespace ArtinAllFieldsProofs.C

theorem nodes_closed : Nodes :=
  ⟨trivMeas_holds, trivEv_holds, trivNorm_holds, rankOneKatzPole_holds, ext1_holds, katzFunctionalEquationRankOne_holds⟩

theorem universalCharacterTheorem_of_rankOneKatzMeasure {p : ℕ} [Fact p.Prime] (B : ArtinSoluble.Z.Base p) (h : B.IsStd) (z : RankOneKatzMeasure B) : ArtinSoluble.C.KatzTypeMainConjecture B :=
  theta_xi_of_rankOneKatzMeasure nodes_closed h z

end ArtinAllFieldsProofs.C
