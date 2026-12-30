import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.DeRhamHypotheses
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam
def RegularAlgebraicModelOfHasWeight : Prop := ∀ {B : Base} (D : Datum B) (lam : RegularWeightTuple D) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), ArtinGalois.Aut.Sph f.φ →
  HasWt lam (hn ▸ f.φ) → ∃ f' : RamanujanSelberg.Form D.K, ∃ hn' : f'.n = D.N, (hn' ▸ f'.φ) ∈ ArtinGalois.Aut.SatakeSpan (hn ▸ f.φ) ∧ ArtinGalois.Aut.Sph f'.φ ∧
    (∀ᶠ w in Filter.cofinite, ∀ a, RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a) ∧ UnitaryTraceFormula.RegAlg f'
end ArtinGalois.CuspidalCohomologyInputs
