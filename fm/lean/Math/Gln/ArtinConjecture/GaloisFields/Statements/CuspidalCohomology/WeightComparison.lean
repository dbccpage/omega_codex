import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.FlathHypothesis
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam
def CoefficientModuleIsAlgebraic : Prop := ∀ {B : Base} (D : Datum B) (lam : RegularWeightTuple D) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V), SigOfV D lam σ → ∃ wt : (D.K →+* ℂ) → Fin D.N → ℤ, ArtinGalois.RCt.IsWt wt σ
def RegularAlgebraicOfHasWeight : Prop := ∀ {B : Base} (D : Datum B) (lam : RegularWeightTuple D) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), ArtinGalois.Aut.Sph f.φ →
  HasWt lam (hn ▸ f.φ) → UnitaryTraceFormula.RegAlg f
end ArtinGalois.CuspidalCohomologyInputs
