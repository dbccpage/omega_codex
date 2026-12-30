import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.Defs

namespace PadicSections
namespace G

def KummerCrossedHomFacts {ι D P : Type} [Group D] [TopologicalSpace D] [Group P] [TopologicalSpace P]
    (π : P →* D) (de : P) (cp : ι → P) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DistribMulAction D A] : Prop :=
  CuspGeneratorsFixOnlyZero (fun i => π (cp i)) A ∧ HasTrivialInvariants D A ∧ ParabolicCrossedHomPrincipal (fun i => π (cp i)) A ∧
    ParabolicCrossedHomValuesAugmentation π de cp A ∧ CuspRestrictionH1Surjective π cp A

theorem hasTrivialInvariants_of_D1a {ι D A : Type} [Group D] [AddCommGroup A] [DistribMulAction D A]
    (c : ι → D) [Nonempty ι] (h : CuspGeneratorsFixOnlyZero c A) : HasTrivialInvariants D A := by
  intro m hm
  exact h (Classical.arbitrary ι) m (hm _)

theorem kummerCrossedHomFacts_of {ι D P : Type} [Group D] [TopologicalSpace D] [Group P] [TopologicalSpace P]
    (π : P →* D) (de : P) (cp : ι → P) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DistribMulAction D A] (h1a : CuspGeneratorsFixOnlyZero (fun i => π (cp i)) A) (h1b : HasTrivialInvariants D A)
    (h1c : ParabolicCrossedHomPrincipal (fun i => π (cp i)) A) (h2 : ParabolicCrossedHomValuesAugmentation π de cp A) (h3 : CuspRestrictionH1Surjective π cp A) :
    KummerCrossedHomFacts π de cp A :=
  ⟨h1a, h1b, h1c, h2, h3⟩

end G
end PadicSections
