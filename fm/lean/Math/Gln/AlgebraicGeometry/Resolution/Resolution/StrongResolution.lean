import Mathlib
import Gln.AlgebraicGeometry.Resolution.Statement
import Gln.AlgebraicGeometry.Resolution.Statement.Unrestricted

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

def IsStrongResolution (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
    (s : BlowupSeq X) : Prop :=
  AlgebraicGeometry.Smooth (s.topMap ≫ f) ∧
  AlgebraicGeometry.IsProper s.topMap ∧
  CategoryTheory.IsIso
    (AlgebraicGeometry.morphismRestrict s.topMap f.smoothLocus) ∧
  Dense (s.topMap.base ⁻¹' (f.smoothLocus : Set X)) ∧
  s.CentersOver ((singularLocus f : TopologicalSpace.Closeds X) : Set X) ∧
  ResolutionDef8 (reducedPreimage s.topMap (singularLocus f))

theorem isResolutionRule_iff (R : ResolutionRule.{u}) :
    IsResolutionRule R ↔
      ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
        (f : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType f]
        [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.IsReduced X],
        IsStrongResolution k X f (R k X f) :=
  Iff.rfl

end Hironaka

end
