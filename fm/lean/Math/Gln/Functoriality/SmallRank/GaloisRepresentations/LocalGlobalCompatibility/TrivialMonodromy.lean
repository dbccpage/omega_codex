import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AttachedGaloisRepresentations
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
variable {m : ℕ}
def NoN {x : Pt} (φ : Par x) : Prop := ∀ e ∈ φ, e.1.2 = 0
def IsAttachedSemisimple (π : AutomorphicRepresentationsGL.FC m) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) : Prop :=
  AutomorphyLifting.E.IsAttachedHalfExponent π.π ι (AutomorphyLifting.E.hf m) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal π.k) (gen r)
def CompatibleAtTrivialMonodromyPlaces (π : AutomorphicRepresentationsGL.FC m) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) : Prop :=
  ∀ P hP, (l : Zb) ∉ P → NoN (π.normalizedTwistParameter P hP) → wdPar (π.pt P hP) ι (fun g => (gen r g).val) = π.normalizedTwistParameter P hP
def LocalGlobalTrivialMonodromyTotallyReal : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)),
  m.Prime → π.IsRegularAlgebraicSelfDual → IsAttachedSemisimple π l ι r → CompatibleAtTrivialMonodromyPlaces π l ι r
def LocalGlobalTrivialMonodromyCM : Prop := ∀ (m : ℕ) (π : AutomorphicRepresentationsGL.FC m) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)),
  0 < m → π.IsRegularAlgebraicConjSelfDualCM → IsAttachedSemisimple π l ι r → CompatibleAtTrivialMonodromyPlaces π l ι r
end AutomorphyLifting.TrivialMonodromyCompatibility
