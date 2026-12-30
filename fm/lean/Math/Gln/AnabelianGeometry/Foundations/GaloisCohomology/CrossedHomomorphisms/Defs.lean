import Mathlib

namespace PadicSections
namespace G

section
variable {D P A : Type} [Group D] [Group P] [AddCommGroup A] [DistribMulAction D A]

def IsCrossedHomThrough (π : P →* D) (f : P → A) : Prop :=
  ∀ g h, f (g * h) = f g + π g • f h

def IsPrincipalCrossedHom (π : P →* D) (f : P → A) : Prop :=
  ∃ m : A, ∀ g, f g = π g • m - m

def IsPrincipalCrossedHomAt (π : P →* D) (f : P → A) (x : P) : Prop :=
  ∃ m : A, f x = π x • m - m

def HasTrivialFixedPointsOf (g : D) (A : Type) [AddCommGroup A] [DistribMulAction D A] : Prop :=
  ∀ m : A, g • m = m → m = 0

def AugmentationSubgroupClosure (D A : Type) [Group D] [AddCommGroup A] [DistribMulAction D A] [TopologicalSpace A] :
    Set A :=
  closure ((AddSubgroup.closure {x : A | ∃ g : D, ∃ m : A, x = g • m - m} : AddSubgroup A) : Set A)

end

section
variable {ι D P A : Type} [Group D] [TopologicalSpace D] [Group P] [TopologicalSpace P]
  [AddCommGroup A] [TopologicalSpace A] [DistribMulAction D A]

def CuspGeneratorsFixOnlyZero (c : ι → D) (A : Type) [AddCommGroup A] [DistribMulAction D A] : Prop :=
  ∀ i, HasTrivialFixedPointsOf (c i) A

def HasTrivialInvariants (D A : Type) [Group D] [AddCommGroup A] [DistribMulAction D A] : Prop :=
  ∀ m : A, (∀ g : D, g • m = m) → m = 0

def ParabolicCrossedHomPrincipal (c : ι → D) (A : Type) [AddCommGroup A] [TopologicalSpace A] [DistribMulAction D A] :
    Prop :=
  ∀ f : D → A, Continuous f → IsCrossedHomThrough (MonoidHom.id D) f →
    (∀ i, IsPrincipalCrossedHomAt (MonoidHom.id D) f (c i)) → IsPrincipalCrossedHom (MonoidHom.id D) f

def ParabolicCrossedHomValuesAugmentation (π : P →* D) (de : P) (cp : ι → P) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DistribMulAction D A] : Prop :=
  ∀ n : A, (∃ f : P → A, Continuous f ∧ IsCrossedHomThrough π f ∧ (∀ i, IsPrincipalCrossedHomAt π f (cp i)) ∧ f de = n) ↔
    n ∈ AugmentationSubgroupClosure D A

def CuspRestrictionH1Surjective (π : P →* D) (cp : ι → P) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DistribMulAction D A] : Prop :=
  ∀ a : ι → A, ∃ f : P → A, Continuous f ∧ IsCrossedHomThrough π f ∧
    ∀ i, ∃ m : A, f (cp i) - a i = π (cp i) • m - m

end

end G
end PadicSections
