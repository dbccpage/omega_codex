import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.LocalExistence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.CuspidalOccurrence
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.Aut
def OccurrenceInSomeDegree : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (lam : RegularWeightTuple D) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V),
  SigOfV D lam σ → ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N),
  Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → HasWt lam (hn ▸ f.φ) →
  (∃ ψ ∈ SatakeSpan (hn ▸ f.φ), ψ ≠ 0 ∧ ∀ u ∈ U, ∀ h g, IsFinPartA D u h → ψ (g * h) = ψ g) → ∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥
def SecondChainedImplication : Prop := OccurrenceForSatakeEquivalentForm → OccurrenceInSomeDegree → WtConv → FixVec → SphLine → LocIrr → LocEx → BurnsideSubalgebraEqTop → GlobalHeckeOperatorExists → CoefficientModuleIsAlgebraic → RegularAlgebraicModelOfHasWeight → CuspidalCohomologyOfFlath
end ArtinGalois.CuspidalOccurrence
