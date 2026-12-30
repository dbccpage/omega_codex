import Gln.ArtinConjecture.GaloisFields.Statements.CuspForms.LocalIsomorphismGlobal
import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.SmallParameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbeddingSmallness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
open LocalCorrespondence (lf)
def SmallLoc : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (π : AutomorphicRepresentationsGL.Cusp k (Fin m)) (v : RamanujanSelberg.Pl k)
    (M : LocalCorrespondence.LocalFieldModel (lf v)), 0 < m → π.Unitary → LocalLanglandsCorrespondence.SmP (AutomorphicRepresentationsGL.rec' M.pt (Fin m) (AutomorphicRepresentationsGL.Ld.pull M.c (π.loc v)))
def InducedEmbedsOfGlobalIdOfSmall : Prop := ArtinGalois.AutomorphicHeckeAnalysis.LocalStrongMultiplicityOne.GlobId → SmallLoc → ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbedsInLocalComponent
end ArtinGalois.AutomorphicHeckeAnalysis.InducedEmbeddingSmallness
