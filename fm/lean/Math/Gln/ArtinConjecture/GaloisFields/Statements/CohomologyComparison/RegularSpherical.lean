import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CochainTensorDecomposition
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.RegularAlgebraicWeight
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
def RegularAlgebraicOfSameSpace : Prop := ∀ {B : Base} (D : Datum B) (f f' : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (hn' : f'.n = D.N),
  ArtinGalois.Aut.Sph f.φ → ArtinGalois.Aut.Sph f'.φ → ArtinGalois.Aut.SatakeSpan (hn' ▸ f'.φ) = ArtinGalois.Aut.SatakeSpan (hn ▸ f.φ) → UnitaryTraceFormula.RegAlg f' → UnitaryTraceFormula.RegAlg f
def SgnCmpN3 : Prop := ArtinGalois.CuspidalCohomologyInputs.CoefficientModuleIsAlgebraic → ArtinGalois.CuspidalCohomologyInputs.RegularAlgebraicModelOfHasWeight → RegularAlgebraicOfSameSpace → DegDec → CountOps → SgnCmpN2
end ArtinGalois.Fam
