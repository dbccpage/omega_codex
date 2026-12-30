import Gln.AnabelianGeometry.Foundations.PadicGroups.NonscalarKernel.StableSubspaces

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

def NonscalarKernelOverFractionField : Prop :=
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
    (∀ Z : Submodule (FractionRing R) (Fin n → FractionRing R), StableBy rh K' Z →
      ∃ Z' : Submodule (FractionRing R) (Fin n → FractionRing R), IsCompl Z Z' ∧
        StableBy rh (ClosedCommutator HH) Z') →
    (∀ c : Matrix (Fin n) (Fin n) (FractionRing R), (∀ k ∈ K', c * fracMat (rh k) = fracMat (rh k) * c) →
      ∀ g ∈ ClosedCommutator HH, c * fracMat (rh g) = fracMat (rh g) * c) →
    ∃ k ∈ ClosedCommutator HH, rh k = 1 ∧ ¬ IsScal (pi k)

end Hzk
end G
end PadicSections
