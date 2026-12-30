import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Abelianization

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusZeroNumberField

open NrLE

def IsInnerContinuousAut {D : Type} [Group D] [TopologicalSpace D] (de : D ≃ₜ* D) : Prop :=
  ∃ g : D, ∀ y, de y = g * y * g⁻¹

def IsMarkedProLGroup (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {I : Type} [DecidableEq I] (x : I → D) (ch : I → D →* Multiplicative ℤ_[l]) : Prop :=
  (∀ y : D, y ≠ 1 → ∃ V : OpenNormalSubgroup D, y ∉ (V : Subgroup D)) ∧
  (∀ V : OpenNormalSubgroup D, ∃ k : ℕ, Nat.card (D ⧸ (V : Subgroup D)) = l ^ k) ∧
  Gen x ∧ Ce x ∧ Sep D ∧ IsDualCharacterFamily₂ l x ch ∧
  (∀ j, 1 ≤ j → ∀ y ∈ ClosedLowerCentralTerm D j, ∀ N : ℕ, N ≠ 0 → y ^ N ∈ ClosedLowerCentralTerm D (j + 1) → y ∈ ClosedLowerCentralTerm D (j + 1)) ∧
  ∀ i (V : OpenNormalSubgroup D), ∃ k : ℕ, x i ^ (l ^ k) ∈ (V : Subgroup D)

def IsMarkedContinuousAction {H D : Type} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {I : Type} (x : I → D) (r : H → D ≃ₜ* D) : Prop :=
  (∀ h h' y, r (h * h') y = r h (r h' y)) ∧ (∀ y, r 1 y = y) ∧
  Continuous (fun p : H × D => r p.1 p.2) ∧
  ∀ h i, ∃ f : D, (ZpowersClosure x i).map (r h).toMulEquiv.toMonoidHom = MulAut.conj f • ZpowersClosure x i

end GenusZeroNumberField

def MarkedProLActionRigidity : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]), (∃ i, i ≠ i0) → GenusZeroNumberField.IsMarkedProLGroup l D x ch →
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (r r' : H → D ≃ₜ* D), GenusZeroNumberField.IsMarkedContinuousAction x r → GenusZeroNumberField.IsMarkedContinuousAction x r' →
  ∀ LD : Set (H × (D ≃ₜ* D) × ℕ),
    (∀ t ∈ LD, 2 ≤ t.2.2 ∧ NrLE.ExistsConjugatorAtDepth x i0 1 t.2.1 ∧ (∀ y, r' t.1 (t.2.1 y) = t.2.1 (r t.1 y)) ∧
      ∀ i, ∃ g : D, r' t.1 (x i) = g * x i ^ t.2.2 * g⁻¹) →
  ∀ (h0 : H) (q0 : ℕ), (h0, ContinuousMulEquiv.refl D, q0) ∈ LD →
  ∀ J : Subgroup H, (∀ j ∈ J, GenusZeroNumberField.IsInnerContinuousAut (r j) ∧ GenusZeroNumberField.IsInnerContinuousAut (r' j)) →
    closure {y : H | ∃ t ∈ LD, ∃ k : ℕ, 1 ≤ k ∧ ∃ j ∈ J, y = t.1 ^ k * j} = Set.univ →
  (∀ h : H, ∃ g : D, ∀ y, r' h y = g * r h y * g⁻¹) ∧ ∀ t ∈ LD, GenusZeroNumberField.IsInnerContinuousAut t.2.1

end G
end PadicSections
