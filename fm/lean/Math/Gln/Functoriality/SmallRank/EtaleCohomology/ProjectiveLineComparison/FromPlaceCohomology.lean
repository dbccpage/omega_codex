import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.GabberPrinciple
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Main
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.PointStatements
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.SphereCharts
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.InverseLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.PlacesCompact
namespace UniformisedCohomology
theorem stCP1Of (Λ : Type) [CommRing Λ] (n : ℕ) [EtaleCohomologyTheory.Tor Λ n] (h1 : PlaceSpaceHOneVanishing Λ n) (h2 : PlaceSpaceHTwoVanishing Λ n) : ComparisonProjectiveLine Λ n :=
  comparisonProjectiveLine_of_gabber n Λ stInt (TopMain.calcRel Λ) (TopMain.calcC0 Λ) (stPT_of_homeo_of_placesCompactHausdorff stHomeo placesCompactHausdorff_holds)
    (placeSpaceAcyclic_of Λ n placesCompactHausdorff_holds (TopMain.calcH0 Λ) (stConnL placesCompactHausdorff_holds stPlRes fun K _ _ _ _ _ => stConnK K)
      (placeSpaceCohDimTwo_of_cohDim Λ placesCompactHausdorff_holds stPlRes (fun K _ _ _ _ _ => stOpenZ K) (TopMain.cohomological_dim_zero_holds Λ) (TopMain.cohDimEuclideanSubspace_holds Λ)
        (TopMain.cohDimFibration_holds Λ)) h1 h2)
end UniformisedCohomology
