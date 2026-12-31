import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.LocalConstants
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.FinitePlaceRatio
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.HeckeApproximation
import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
set_option autoImplicit false
namespace ArtinGaloisProofs.LocalFactorComparisonTwist

theorem localFactorComparison_of_heckeApproximation (hHk : ArtinGalois.HeckeCharacterApproximation.HeckeApproximationReduction) : ArtinGalois.LocalConstantReductions.GammaQuotientOfLocalConstants := by
  intro hLoc hMain hBase hOps a ε r hL F _ _ φ ψ hSmallSpreadSmallDefect hGam
  have hWD : ArtinGalois.EL.WDa := ArtinGaloisProofs.WeilDeligneDecomposition.main
  have hH := hHk hLoc hMain hBase hOps
  refine ⟨fun v D Φ hΦ hdet => fin_clause hL hLoc hMain hOps hWD hH φ ψ hSmallSpreadSmallDefect hGam v D Φ hΦ hdet,
    fun w hw e t => real_clause φ ψ w hw e t (inf_isolate hL hLoc hMain hOps hWD hH φ ψ hSmallSpreadSmallDefect hGam w _ _),
    fun w hw k t => complex_clause φ ψ w hw k t (inf_isolate hL hLoc hMain hOps hWD hH φ ψ hSmallSpreadSmallDefect hGam w _ _)⟩

end ArtinGaloisProofs.LocalFactorComparisonTwist

theorem ArtinGalois.ConditionalReductions.localFactorComparison_holds : ArtinGalois.ConditionalReductions.GammaQuotientOfHeckeApproximation := ArtinGaloisProofs.LocalFactorComparisonTwist.localFactorComparison_of_heckeApproximation
