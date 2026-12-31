import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.WeightsFixedVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.CuspidalOccurrence
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def LevConj : Prop := ∀ {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) U Uw S (A : RamanujanSelberg.Pl D.K → Multiset ℂ), Lev D U Uw S →
  ∃ U' Uw', Lev D U' Uw' S ∧ (∀ w, Uw' w ≤ RamanujanSelberg.KO w D.N) ∧ (∀ w ∉ S, Uw' w = Uw w) ∧
    (∀ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥ ↔ GeneralisedHeckeEigenspace₂ D U' σ S A i ≠ ⊥) ∧
    ∀ (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), (∃ ψ ∈ SatakeSpan (hn ▸ f.φ), ψ ≠ 0 ∧ ∀ u ∈ U, ∀ h g, IsFinPartA D u h → ψ (g * h) = ψ g) →
      ∃ ψ ∈ SatakeSpan (hn ▸ f.φ), ψ ≠ 0 ∧ ∀ u ∈ U', ∀ h g, IsFinPartA D u h → ψ (g * h) = ψ g
def OccurrenceOfLevelConjugation : Prop := CoefficientModuleIsAlgebraic → CuspFormWeightCompatibility → FixLoc → LevConj → OccurrenceInSomeDegree
end ArtinGalois.CuspidalOccurrence
