import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

class WRing (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [TopologicalSpace R] : Prop where
  free : Module.Free ℤ_[p] R
  fin : Module.Finite ℤ_[p] R
  top : IsModuleTopology ℤ_[p] R

def IsScal {n : Type} [Fintype n] [DecidableEq n] {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup n R) : Prop :=
  ∃ r : R, (g : Matrix n n R) = Matrix.scalar n r

def ClosedCommutator (HH : Type) [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH] : Subgroup HH :=
  (commutator HH).topologicalClosure

def NonscalarKernelLemma : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R R0 : Type) [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [TopologicalSpace R] [WRing p R] [CommRing R0] [IsDomain R0] [Algebra ℤ_[p] R0]
    [TopologicalSpace R0] [WRing p R0]
    (HH : Type) [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH] [CompactSpace HH]
    [TotallyDisconnectedSpace HH] (n : ℕ)
    (rh : HH →* Matrix.GeneralLinearGroup (Fin n) R) (pi : HH →* Matrix.GeneralLinearGroup (Fin 2) R0),
    (∀ i j, Continuous fun g => (rh g : Matrix (Fin n) (Fin n) R) i j) →
    (∀ i j, Continuous fun g => (pi g : Matrix (Fin 2) (Fin 2) R0) i j) →
    (∀ s : Matrix.SpecialLinearGroup (Fin 2) R0, ∃ h, (pi h : Matrix (Fin 2) (Fin 2) R0) = s) →
    ∀ K' : Subgroup HH, (∀ k ∈ K', pi k = 1) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : ι → Submodule (AlgebraicClosure (FractionRing R))
        (Fin n → AlgebraicClosure (FractionRing R))),
      DirectSum.IsInternal Y →
      (∀ i, Y i ≠ ⊥ ∧ ∀ Z : Submodule (AlgebraicClosure (FractionRing R))
          (Fin n → AlgebraicClosure (FractionRing R)), Z ≤ Y i →
        (∀ k ∈ K', ∀ z ∈ Z, ((rh k : Matrix (Fin n) (Fin n) R).map
          (algebraMap R (AlgebraicClosure (FractionRing R)))).mulVec z ∈ Z) → Z = ⊥ ∨ Z = Y i) →
      (∀ g ∈ ClosedCommutator HH, ∀ i, ∀ y ∈ Y i, ((rh g : Matrix (Fin n) (Fin n) R).map
          (algebraMap R (AlgebraicClosure (FractionRing R)))).mulVec y ∈ Y i) →
    ∃ k ∈ ClosedCommutator HH, rh k = 1 ∧ ¬ IsScal (pi k)

def SL2Trans : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (v w : Fin 2 → R), IsUnit (v 0) ∨ IsUnit (v 1) →
    IsUnit (w 0) ∨ IsUnit (w 1) →
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) R, (g : Matrix (Fin 2) (Fin 2) R).mulVec v = w

end Hzk
end G
end PadicSections
