import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.Unobstructed
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.JacobianCriterion
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.LiftingAssembly
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function
open scoped Classical Matrix

theorem lift {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S : D.K.Lev}
    (lev : D.IsLevel A.set S) (deep : S.IsDeep)
    (no : ∀ (B κ : Type) [CommRing B] [IsCNL B] [IsDomain B] [Field κ] [CharZero κ] [Algebra B κ] [IsFractionRing B κ],
      ((p : B) ∈ maximalIdeal B) →
      IsUnobstructedAtLevel S (Representation.trivial B D.K.K.toSubgroup κ))
    (𝔭 : Ideal (𝒰 O D.K n)) [𝔭.IsPrime] (m : sols O n S ≤ 𝔭) (hp : (p : 𝒰 O D.K n) ∉ 𝔭)
    (le : plainSolutionIdeal O (0 : Exp Empty n) D.K.G S ≤ (sols O n S).comap (plainToLadder O D n))
    (Λ R : Type) [CommRing Λ] [IsCNL Λ] [CommRing R] [Algebra Λ R] [Algebra Λ (𝒰 O D.K n ⧸ sols O n S)]
    (j : PlainUniversalRing O D Empty n ⧸ plainSolutionIdeal O (0 : Exp Empty n) D.K.G S →+* Λ) (f : R →+* 𝒰 O D.K n ⧸ sols O n S)
    (ε : FractionRing (𝒰 O D.K n ⧸ 𝔭) →+ R)
    (o : Surjective (algebraMap Λ (𝒰 O D.K n ⧸ sols O n S)))
    (c : ∀ a, algebraMap Λ (𝒰 O D.K n ⧸ sols O n S) (j a) = Ideal.quotientMap (sols O n S) (plainToLadder O D n).toRingHom le a)
    (sm : ArtinAllFields.EF.Smo.Small Λ (𝒰 O D.K n ⧸ 𝔭) f ((algebraMap (𝒰 O D.K n ⧸ 𝔭) (FractionRing (𝒰 O D.K n ⧸ 𝔭))).comp (Ideal.Quotient.factor m)) ε) :
    ∃ (s : 𝒰 O D.K n ⧸ sols O n S →+* R) (N : Submodule Λ R), N.FG ∧ (∀ u, s u ∈ N) ∧ (∀ u, f (s u) = u) ∧
      ∀ a, s (Ideal.quotientMap (sols O n S) (plainToLadder O D n).toRingHom le a) = algebraMap Λ R (j a) :=
  liftMain lev deep no 𝔭 m hp le Λ R j f ε o c sm

end ArtinAllFieldsProofs.LiftingAtP
