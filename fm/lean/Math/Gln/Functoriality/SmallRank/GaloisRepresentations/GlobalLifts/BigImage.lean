import Gln.Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
namespace TotallyRealModularity
theorem inertia_preserves_SL2_holds : UnramifiedExtensionKeepsSLTwo := SLTwoPerfect.inertia_preserves_SL2
theorem adequate_conj_SL2_holds : AdequacyOfBigResidualImage := SLTwoPerfect.adequate_conj_SL2
theorem solB : IntersectionSolubleTotallyReal₂ := SLTwoPerfect.solB
end TotallyRealModularity
