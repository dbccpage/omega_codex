import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.CompletedRepresentation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.Pullback
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.Main02
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerExtensions.KernelRotation
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Functoriality
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.FiniteMain
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Flat
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolarisedExtension.SpanningIrreducible
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeries.AlgebraicIsConstant
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.FrameExistence
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.Main
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.PowerSeriesNormalization
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionNormal
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.ReducedCharZero
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.ReducedCharP
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.ReducedFibreCriterion
namespace ArtinSoluble.L.Fix
open ArtinGalois.ReciprocityTheoremAssembly

theorem family_alg_holds : Alg := by
  have exc := completionNormalOfParts_holds hatBasic_holds hatFinite_holds noetherNormalisationAtPrime_holds powerSeriesCompletionNormal_holds
    (completionReducedCharZero_holds hatBasic_holds hatFinite_holds noetherNormalisationAtPrime_holds powerSeriesCompletionNormal_holds) (completionReducedCharP_holds hatBasic_holds) normalOfFlatValuation_holds
  exact ⟨⟨@ArtinSoluble.ClassicalResults.chebotarev, @ArtinSoluble.GQ.chebotarev, @ArtinSoluble.chebotarev, @ArtinSoluble.Place.exists_unramChar, @ArtinSoluble.Place.IsFixed.exists_qPlace,
    @ArtinSoluble.exists_mem_I_eps_eq, @ArtinSoluble.Place.IsFrob.isDeep_iff⟩, exc, hatBasic_holds, hatFinite_holds, hatFlat_holds, frameExC_holds, r10_2_holds,
    r15_3alg_holds, vFacts_holds⟩
theorem gw_holds : GrunwaldWangSplitAboveP := grunwaldWang_holds
theorem family_rep_holds : CompletedRepresentationExists := r11_rep_holds
theorem pullback_holds : AxisBaseChange := r11_pull_holds

end ArtinSoluble.L.Fix
