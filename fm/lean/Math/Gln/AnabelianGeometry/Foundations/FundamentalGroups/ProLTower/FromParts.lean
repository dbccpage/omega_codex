import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.CountAtEveryPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.GeometricSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Surjectivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Frobenius
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Lifting
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Hyperbolicity

noncomputable section

namespace PadicSections
namespace G
namespace TowerComparisonFromParts

open B HR AffineCurveCorrespondences ConstantCompositumTower TowerPlaceCountReduction

theorem br2_of_parts (h1 : TowerStable) (h4 : TowerRestrictionKernel₃) (h3 : PlacesOverExcludedFinite) (h9 : TowerCountAtEveryPlace) : GeometricFunctionFieldTowerExists :=
  br2_of h1 CompositumFunctionField.pFun h3 h4 TowerRestrictionSurjective.pSurj TowerFrobenius.pFrob (CompositumHyperbolicity.pHyp_of h3) TowerAutomorphismLift.pLift h9 towerComparisonWithTopology_holds

theorem br_of_pStab_of_pKer_of_finite_of_pSc (h1 : TowerStable) (h4 : TowerRestrictionKernel₃) (h3 : PlacesOverExcludedFinite) (h9 : TowerCountAtEveryPlace) : Br :=
  towerComparisonOfRefined_holds (br2_of_parts h1 h4 h3 h9)

end TowerComparisonFromParts
end G
end PadicSections
