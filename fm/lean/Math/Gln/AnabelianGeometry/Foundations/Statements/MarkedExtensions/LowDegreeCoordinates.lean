import Gln.AnabelianGeometry.Foundations.Assembly.SectionsOfLine.MarkedExtensions
import Gln.AnabelianGeometry.Foundations.Statements.MarkedExtensions.SecondGradedPiece

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

def AuxiliaryStatementFifteen : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [TotallyDisconnectedSpace H] (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) (σ : Fin m ≃ ι) (x : ι → H), CgProL l H → CgFreeOn l (x ∘ σ) →
  ∃ (ab : H → ι → ℤ_[l]) (b : H → ι → ι → ℤ_[l]), Continuous ab ∧ Continuous b ∧ (∀ i, ab (x i) = Pi.single i 1) ∧
    (∀ g h : H, ab (g * h) = ab g + ab h ∧ ∀ i j, b (g * h) i j = b g i j + b h i j + ab g i * ab h j) ∧
    (∀ g : H, ab g = 0 ↔ g ∈ (commutator H).topologicalClosure) ∧ ∀ (g : H) (z : ℤ_[l]), ∃ y ∈ (Subgroup.zpowers g).topologicalClosure, ab y = z • ab g
def HGn : Prop := ForallPlaceSetting fun p l _ _ K _ _ u F Q => ∀ (n : ℕ) (X : MarkedExtension K n), H1 p l X F Q → 3 ≤ n ∧ CgProL l X.π.ker ∧ ∃ x : Fin n → X.π.ker,
  (∀ i, GenusZeroNumberField.KernelMarkedClosure X.π.ker x i = GenusZeroNumberField.KernelMarkedClosure X.π.ker X.c i) ∧ (List.ofFn x).prod ∈ (commutator X.π.ker).topologicalClosure ∧
  (∀ (m : ℕ) (σ : Fin m → Fin n), Function.Injective σ → m + 1 = n → CgFreeOn l (x ∘ σ)) ∧
  ∀ (i : Fin n) (f z : X.π.ker), z ∈ GenusZeroNumberField.KernelMarkedClosure X.π.ker x i → z ≠ 1 → f * z * f⁻¹ ∈ GenusZeroNumberField.KernelMarkedClosure X.π.ker x i → f ∈ GenusZeroNumberField.KernelMarkedClosure X.π.ker x i
def LowDegreeCoordinatesFirstReduction : Prop := TripodProfiniteGroupLemma → AuxiliaryStatementFifteen → HGn → WeightedCharacterStatement → MarkedExtensionRigidity
def LowDegreeCoordinatesSecondReduction : Prop := TripodProfiniteGroupLemma → AuxiliaryStatementFifteen → HGn → WeightedCharacterStatement → InnerOfInnerOnSecondGradedPiece


end PuncturedLineSections
end G
end PadicSections
