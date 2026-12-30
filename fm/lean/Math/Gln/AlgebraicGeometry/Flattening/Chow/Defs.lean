import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory

attribute [local instance] MvPolynomial.gradedAlgebra in
noncomputable def projectiveSpaceInt (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))

noncomputable def projSpace (n : ℕ) (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S) (terminal.from (projectiveSpaceInt.{u} n))

noncomputable def projSpace.over (n : ℕ) (S : Scheme.{u}) : projSpace n S ⟶ S :=
  pullback.fst _ _

def IsHQuasiProjective {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projSpace n S), IsImmersion i ∧ i ≫ projSpace.over n S = f

def IsHProjective {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projSpace n S), IsClosedImmersion i ∧ i ≫ projSpace.over n S = f

def IsChowCover {S X X' : Scheme.{u}} (f : X ⟶ S) (π : X' ⟶ X) : Prop :=
  IsHProjective π ∧ IsProper π ∧ Surjective π ∧ IsHQuasiProjective (π ≫ f) ∧
    (IsProper f → IsHProjective (π ≫ f))

def IsModification {X X' : Scheme.{u}} (π : X' ⟶ X) : Prop :=
  (∃ U : X.Opens, Dense (U : Set X) ∧ Dense ((π ⁻¹ᵁ U : X'.Opens) : Set X') ∧ IsIso (π ∣_ U)) ∧
    (IsReduced X → IsReduced X') ∧ (IrreducibleSpace X → IrreducibleSpace X') ∧
    (IsIntegral X → IsIntegral X')

def HeadChowNoeth : Prop :=
  ∀ (S X : Scheme.{u}) [IsNoetherian S] (f : X ⟶ S)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (X' : Scheme.{u}) (π : X' ⟶ X), IsChowCover f π ∧ IsModification π

def HeadChowFin : Prop :=
  ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f], (irreducibleComponents X).Finite →
    ∃ (X' : Scheme.{u}) (π : X' ⟶ X), IsChowCover f π ∧ IsModification π

def HeadChowAll : Prop :=
  ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (X' : Scheme.{u}) (π : X' ⟶ X), IsChowCover f π

def TopChow : Prop :=
  HeadChowNoeth.{u} ∧ HeadChowFin.{u} ∧ HeadChowAll.{u}

end FlatteningTheory
