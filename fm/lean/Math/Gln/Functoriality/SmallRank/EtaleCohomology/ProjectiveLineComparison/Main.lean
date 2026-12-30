import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.FromPlaceCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.DimensionOne
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.MeromorphicZeros
namespace UniformisedCohomology
theorem comparisonProjectiveLine_holds (Λ : Type) [CommRing Λ] (n : ℕ) [EtaleCohomologyTheory.Tor Λ n] : ComparisonProjectiveLine Λ n :=
  stCP1Of Λ n (placeSpaceHOneVanishing_of_constantCoeffHOne Λ n (TopMain.continuity_holds Λ) (TopMain.calcH1 Λ))
    (placeSpaceHTwoVanishing_holds Λ n placesCompactHausdorff_holds stPlRes (TopMain.continuity_holds Λ) (TopMain.mayer_vietoris_holds Λ) (TopMain.tautness_holds Λ) (TopMain.cohomological_dim_zero_holds Λ)
      (TopMain.cohDimEuclideanSubspace_holds Λ) (TopMain.cohDimFibration_holds Λ) (TopMain.calcH1 Λ) (fun K _ _ _ _ _ => stCov K)
      (fun K _ _ _ _ _ => stOpenZ K))
end UniformisedCohomology
