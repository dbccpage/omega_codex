import Mathlib
import Gln.AlgebraicGeometry.Resolution.Coordinates.SmoothRegular
import Gln.AlgebraicGeometry.Resolution.ForMathlib.IrreducibleComponentsToolbox

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

def SmoothComponentsDisjointProp : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)),
    AlgebraicGeometry.Smooth p →
    ∀ C₁ ∈ irreducibleComponents ↥X, ∀ C₂ ∈ irreducibleComponents ↥X,
      C₁ ≠ C₂ → Disjoint C₁ C₂

theorem smoothComponentsDisjoint : SmoothComponentsDisjointProp.{u} := by
  intro k _ X p hp C₁ h₁ C₂ h₂ hne
  have : AlgebraicGeometry.Smooth p := hp
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne
    (irreducibleComponents_eq_of_stalk_isDomain X
      (fun y => isDomain_stalk_of_smooth p y) h₁ h₂ hx₁ hx₂)

end Hironaka
