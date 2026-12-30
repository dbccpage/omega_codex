import Mathlib
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace Hironaka

def IsSmoothFunctorial (R : ResolutionRule.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ],
    φ ≫ f = f' → IsPullbackSeq φ (R k X' f') (R k X f)

def StrongResolutionOfSingularitiesCharZero : Prop :=
  ∃ R : ResolutionRule.{u},
    IsResolutionRule R ∧ IsSmoothFunctorial R ∧ IsFieldFunctorial R

theorem isSmoothOfRelDimFunctorial_of_isSmoothFunctorial
    {R : ResolutionRule.{u}} (h : IsSmoothFunctorial R) :
    IsSmoothOfRelDimFunctorial R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  have : AlgebraicGeometry.Smooth φ := SmoothOfRelativeDimension.smooth r φ
  exact h k X X' f f' φ hφ

theorem strongResolutionOfSingularitiesCharZeroRelDim_of_strong
    (h : StrongResolutionOfSingularitiesCharZero.{u}) :
    StrongResolutionOfSingularitiesCharZeroRelDim.{u} := by
  obtain ⟨R, hres, hsm, hfield⟩ := h
  exact ⟨R, hres, isSmoothOfRelDimFunctorial_of_isSmoothFunctorial hsm, hfield⟩

end Hironaka

end
