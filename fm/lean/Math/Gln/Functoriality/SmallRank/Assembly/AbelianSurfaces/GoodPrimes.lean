import Gln.Functoriality.SmallRank.Assembly.AbelianSurfaces.RealEndomorphisms
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.ModularCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.UnipotentInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.ExactTensorProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.ExactPotentiallyAbelian
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemMemberProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.EntireLFunctions
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GoodReductionTorsion
import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.Lemmas
namespace AbelianSurfaceModularity.L
theorem pacc : T.PAc := AbelianSurfaceModularity.pacc jh (clf wt unramifiedAtLFiniteOrder_holds) cmTypeCharacterExact_holds unramifiedAtLFiniteOrder_holds m1c modularSumInductionExact_holds exact_tensor_product_holds mac sol (rational_projective_traces_of_weights unramifiedAtLFiniteOrder_holds wt) inducedUnipotentInertia_holds
theorem i3c : T.I3c := AbelianSurfaceModularity.i3c ok2 ordinaryDistinguishedPrimes_holds ord pac pacc
theorem i4c (p : ℕ) (h : T.OrdinaryFontaineMazurAtPrime p) : T.I4c p :=
  have g := exactModularityRankTwoSystem_of_hypotheses big h exact_tensor_product_third_claim unramifiedAtLFiniteOrder_holds pac
  AbelianSurfaceModularity.i4c p ok2 (traceFreePartSquare_of_pieces (noCharacterOverRealField_of wt unramifiedAtLFiniteOrder_holds ord) endomorphismActionPieces_holds ordinaryDistinguishedPrimes_holds) cl (betaCaseModularExact_of p endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) g ordinaryDistinguishedPrimes_holds ord pacc modularSumInductionExact_holds)
    (gammaCaseExact_of p endomorphismActionPieces_holds odd det (pord endomorphismActionPieces_holds) g ordinaryDistinguishedPrimes_holds ord pacc exact_tensor_product_holds (gammaCaseCharacterExact_of endomorphismActionPieces_holds h90 invariantCharIsDirichletOnInertia_holds) (quadraticInductionModularExact_of m1c modularSumInductionExact_holds) SystemCharacterData.coefficientIntegralityPurity_holds₂) ordinaryDistinguishedPrimes_holds ord pacc
theorem modularityTwoHalves_holds : ModularityTwoHalves := el0 i3c (i4c 0 (fontaineMazur_ordinary_exact_zero (ordinaryFontaineMazurDescent_of_rankTwo TotallyRealModularity.fontaineMazur_ordinary_unramified TotallyRealModularity.shapeO TotallyRealModularity.FontaineLaffaille.ordBox))) ent
theorem s3Good : S3Good := eg3 i3c glue ent good finb
theorem final_of (h : ∀ p, T.OrdinaryFontaineMazurAtPrime p) : Final := ef i3c (fun p => i4c p (h p)) glue ent good finb
end AbelianSurfaceModularity.L
