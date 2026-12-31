import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EigenfunctionModule
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LevelSubgroupOpen
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
def LevelNeighbourhoodOpen : Prop := ∀ (k : Type) [Field k] [NumberField k] (r L : ℕ), 0 < L →
  ∃ U : Set (RamanujanSelberg.G k r), IsOpen U ∧ (1 : RamanujanSelberg.G k r) ∈ U ∧ ∀ u ∈ U, ∀ v : RamanujanSelberg.Pl k, cpt v u ∈ RamanujanSelberg.KO v r ∧
    ∀ i j, Valued.v ((((cpt v u : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1) i j)
      ≤ Valued.v ((L : ℕ) : v.adicCompletion k)
end ArtinGalois.AutomorphicHeckeAnalysis.LevelSubgroupOpen
