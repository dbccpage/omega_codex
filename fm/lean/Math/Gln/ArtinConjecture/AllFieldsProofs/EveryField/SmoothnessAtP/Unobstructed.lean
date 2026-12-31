import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.PoitouTateDuality
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.ObstructionVanishing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function
open scoped Classical Matrix

def IsUnobstructedAtLevel {p : ℕ} [Fact p.Prime] {D : Setting p} (S : D.K.Lev) {B V : Type} [CommRing B] [AddCommGroup V] [Module B V]
    (π : Representation B D.K.K.toSubgroup V) : Prop :=
  ∀ (m : ℕ) (v : Fin m → Place p), IsReps D.K.K S.set v →
    ∀ c t x y, Sha.IsLocallyTrivialisedCocycle S.set v {i | v i ∈ pPlaces p} π c t x y → ∃ u m, Sha.Solves S.set v {i | v i ∈ pPlaces p} π 1 c t u m

theorem noObs {p : ℕ} [Fact p.Prime] {D : Setting p} (A : D.Cls) :
    ∀ᶠ S in far A, ∀ (B κ : Type) [CommRing B] [IsCNL B] [IsDomain B] [Field κ] [CharZero κ] [Algebra B κ] [IsFractionRing B κ],
      ((p : B) ∈ maximalIdeal B) →
      IsUnobstructedAtLevel S (Representation.trivial B D.K.K.toSubgroup κ) := solve_far A

end ArtinAllFieldsProofs.LiftingAtP
