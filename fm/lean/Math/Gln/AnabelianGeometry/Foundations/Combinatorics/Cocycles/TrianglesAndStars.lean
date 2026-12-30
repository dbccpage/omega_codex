import Mathlib
namespace PadicSections
def CocycleEdgesTriangleOrStar : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (PT : Type) (A : Type) [CommRing A] [IsDomain A]
    [CharZero A] (ka : I → I → A) (al be : I → I → PT),
    5 ≤ Fintype.card I →
    (∀ i j, i ≠ j → ka i j ≠ 0 ∧ al i j ≠ be i j) →
    let e : I → I → (PT →₀ A) := fun i j =>
      ka i j • (Finsupp.single (al i j) 1 - Finsupp.single (be i j) 1)
    (∀ i j, i ≠ j → e j i = - e i j) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → e i j + e j k + e k i = 0) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → LinearIndependent A ![e i j, e i k]) →
    ∃ (κ : A) (c : I → PT), κ ≠ 0 ∧ Function.Injective c ∧
      ∀ i j, i ≠ j → e i j = κ • (Finsupp.single (c i) 1 - Finsupp.single (c j) 1)
def DisjointSupportFamiliesAgree : Prop :=
  ∀ (I Z A : Type) [AddCommGroup A] (Af Bf : I → Z → A),
    (∃ i j k : I, i ≠ j ∧ j ≠ k ∧ i ≠ k) →
    (∀ i j z, i ≠ j → Af i z = 0 ∨ Af j z = 0) →
    (∀ i j z, i ≠ j → Bf i z = 0 ∨ Bf j z = 0) →
    (∀ i j, Af i - Af j = Bf i - Bf j) → Af = Bf
end PadicSections
