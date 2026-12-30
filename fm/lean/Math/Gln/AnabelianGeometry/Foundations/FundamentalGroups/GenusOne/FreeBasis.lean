import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneFreeBasis

open HR B

def HasCuspAdaptedFreeProLBasis (l : ℕ) [Fact l.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {F : Subgroup E} {m : ℕ} (c : Fin (m + 1) → F) : Prop :=
  ∃ x : Fin (m + 2) → F, HasNonzeroRiemannRochSpace.Setting l x ∧ (∀ i : Fin (m + 1), 1 ≤ i.1 → x ⟨i.1 + 1, by omega⟩ = c i) ∧
    (∀ fi : List (Fin (m + 2)) → F → ℤ_[l], HasNonzeroRiemannRochSpace.IsWordCoordinateSystem l x fi →
      fi [0] (c 0) = 0 ∧ fi [1] (c 0) = 0 ∧
      (m = 0 → IsUnit (fi [0, 1] (c 0))) ∧ (1 ≤ m → IsUnit (fi [2] (c 0)))) ∧
    Subgroup.normalizer (((Subgroup.zpowers (c 0)).topologicalClosure : Subgroup F) : Set F) =
      (Subgroup.zpowers (c 0)).topologicalClosure

def GenusOneGroupFreeProL : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ) [Fact l.Prime],
  twBase k L A l → (ringChar k).Prime → (∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (ringChar k ^ m) = x) →
  ∀ (m : ℕ) (S : Fin (m + 1) → HPlace k L), IsHyperbolicCurveData k L A 1 S →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (c : Fin (m + 1) → F)
    (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F), IsInertiaMarking F c l S al → HasCuspAdaptedFreeProLBasis l c

end GenusOneFreeBasis
end G
end PadicSections
