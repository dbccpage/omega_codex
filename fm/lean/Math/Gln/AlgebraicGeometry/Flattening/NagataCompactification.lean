import Mathlib

open CategoryTheory AlgebraicGeometry

universe u

namespace FlatteningTheory

def HeadNagata : Prop :=
  ∀ (S X : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
    ∃ (P : Scheme.{u}) (j : X ⟶ P) (g : P ⟶ S), IsOpenImmersion j ∧ IsProper g ∧ j ≫ g = f

end FlatteningTheory
