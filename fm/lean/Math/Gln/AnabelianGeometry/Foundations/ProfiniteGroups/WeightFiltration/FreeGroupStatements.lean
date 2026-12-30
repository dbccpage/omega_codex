import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

def FreeProLHomExists : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (d : ℕ) (x : Fin d → F),
    Setting l x →
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [T2Space P] [TotallyDisconnectedSpace P], CgProL l P → ∀ f : Fin d → P,
    ∃ φ : F →* P, Continuous φ ∧ ∀ i, φ (x i) = f i

def AuxiliaryStatementTwentyEight : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (d : ℕ) (x : Fin d → F),
    Setting l x → ∃ fi : List (Fin d) → F → ℤ_[l], IsWordCoordinateSystem l x fi

def CoordinateFunctionDifferences : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (d : ℕ) (x : Fin d → F)
    (fi : List (Fin d) → F → ℤ_[l]), Setting l x → IsWordCoordinateSystem l x fi →
    (∀ i w g, D x i (fi w) g = match w with
      | [] => 0
      | j :: w' => if j = i then fi w' g else 0) ∧
    ∀ w w', ev x w' (fi w) = if w = w' then 1 else 0

def AuxiliaryStatementTwentyNine : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (d : ℕ) (x : Fin d → F)
    (fi : List (Fin d) → F → ℤ_[l]), Setting l x → IsWordCoordinateSystem l x fi →
  ∀ (M : Type) [AddCommGroup M] [Module ℤ_[l] M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℤ_[l] M] [T2Space M] (ph : F → M) (k : ℕ), Continuous ph →
    (∀ w, k < wordWeight₂ w → IteratedWordDifference x w ph = 0) →
    ∀ g, ph g = sumOverWordsWeightLe k (fun w => fi w g • ev x w ph)

def SeparationProperty₂ : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (d : ℕ) (x : Fin d → F)
    (fi : List (Fin d) → F → ℤ_[l]), Setting l x → IsWordCoordinateSystem l x fi →
    ∀ g h, (∀ w, fi w g = fi w h) → g = h

end HasNonzeroRiemannRochSpace
end G
end PadicSections
