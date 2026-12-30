import Gln.ArtinConjecture.GaloisFields.Statements.FamilySystems.Defs
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Triangularity
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs

theorem nSatake_holds : NSatake := by
  intro k _ _ w N
  exact ⟨fun φ t g x hS ht => ArtinGaloisProofs.a12_satake.clause1 w φ t g x hS ht,
    fun ϖ l hϖ hl => ArtinGaloisProofs.a12_satake.clause2 w ϖ l hϖ hl⟩

end ArtinGalois.BaseChangeLemmaOfInputs
