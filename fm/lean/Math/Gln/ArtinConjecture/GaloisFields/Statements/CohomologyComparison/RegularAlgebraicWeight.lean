import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.RegularSpherical
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
def RegularAlgebraicVectorSameSatake : Prop := ∀ {B : Base} (D : Datum B) (lam : RegularWeightTuple D) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), ArtinGalois.Aut.Sph f.φ →
  HasWt lam (hn ▸ f.φ) → ∃ f' : RamanujanSelberg.Form D.K, ∃ hn' : f'.n = D.N, (hn' ▸ f'.φ) ∈ ArtinGalois.Aut.SatakeSpan (hn ▸ f.φ) ∧ ArtinGalois.Aut.Sph f'.φ ∧
    (∀ w a, RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a) ∧ UnitaryTraceFormula.RegAlg f'
def SgnCmpN4 : Prop := ArtinGalois.CuspidalCohomologyInputs.CoefficientModuleIsAlgebraic → RegularAlgebraicVectorSameSatake → DegDec → CountOps → SgnCmpN2
end ArtinGalois.Fam
