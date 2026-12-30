import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdeal
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Hironaka

variable (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]

def IsDBalanced (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ i < m, derivIdealSheafIter k p i I ^ m ≤ I ^ (m - i)

theorem isDBalanced_iff (I : X.IdealSheafData) (m : ℕ) :
    IsDBalanced k p I m ↔ ∀ i < m, derivIdealSheafIter k p i I ^ m ≤ I ^ (m - i) :=
  Iff.rfl

theorem IsDBalanced.pow_le {I : X.IdealSheafData} {m : ℕ} (h : IsDBalanced k p I m)
    {i : ℕ} (hi : i < m) : derivIdealSheafIter k p i I ^ m ≤ I ^ (m - i) :=
  h i hi

theorem isDBalanced_of_pow_le {I : X.IdealSheafData} {m : ℕ}
    (h : ∀ i < m, derivIdealSheafIter k p i I ^ m ≤ I ^ (m - i)) : IsDBalanced k p I m :=
  h

theorem isDBalanced_one (I : X.IdealSheafData) : IsDBalanced k p I 1 := by
  intro i hi
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  have h : derivIdealSheafIter k p 0 I = I := derivIdealSheafIter_zero k p I
  exact le_of_eq (by rw [h, Nat.sub_zero])

theorem isDBalanced_zero (I : X.IdealSheafData) : IsDBalanced k p I 0 := by
  intro i hi
  exact absurd hi (Nat.not_lt_zero i)

noncomputable def maxContactIdeal (I : X.IdealSheafData) (m : ℕ) : X.IdealSheafData :=
  derivIdealSheafIter k p (m - 1) I

@[simp] theorem maxContactIdeal_eq (I : X.IdealSheafData) (m : ℕ) :
    maxContactIdeal k p I m = derivIdealSheafIter k p (m - 1) I :=
  rfl

theorem maxContactIdeal_one (I : X.IdealSheafData) : maxContactIdeal k p I 1 = I :=
  rfl

theorem maxContactIdeal_ideal (I : X.IdealSheafData) (m : ℕ) (U : X.affineOpens) :
    (maxContactIdeal k p I m).ideal U =
      @derivIdealIter k _ _ _ (sectionsAlgebra k p U.1) (m - 1) (I.ideal U) :=
  derivIdealSheafIter_ideal k p (m - 1) I U

theorem maxContactIdeal_mono {I J : X.IdealSheafData} (m : ℕ) (h : I ≤ J) :
    maxContactIdeal k p I m ≤ maxContactIdeal k p J m :=
  derivIdealSheafIter_mono k p (m - 1) h

theorem le_maxContactIdeal (I : X.IdealSheafData) (m : ℕ) : I ≤ maxContactIdeal k p I m :=
  le_derivIdealSheafIter k p (m - 1) I

def IsMaxContactInvariant (I : X.IdealSheafData) (m : ℕ) : Prop :=
  maxContactIdeal k p I m * derivIdealSheaf k p I ≤ I

theorem isMaxContactInvariant_iff (I : X.IdealSheafData) (m : ℕ) :
    IsMaxContactInvariant k p I m ↔ maxContactIdeal k p I m * derivIdealSheaf k p I ≤ I :=
  Iff.rfl

theorem IsMaxContactInvariant.mul_le {I : X.IdealSheafData} {m : ℕ}
    (h : IsMaxContactInvariant k p I m) : maxContactIdeal k p I m * derivIdealSheaf k p I ≤ I :=
  h

theorem isMaxContactInvariant_of_mul_le {I : X.IdealSheafData} {m : ℕ}
    (h : maxContactIdeal k p I m * derivIdealSheaf k p I ≤ I) : IsMaxContactInvariant k p I m :=
  h

end Hironaka
