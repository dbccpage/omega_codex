import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.VertexKernelTriviality
noncomputable section

def CentralFormStatement (p l : ℕ) [Fact p.Prime] [Fact l.Prime] : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (α β : Fin g → F), 2 ≤ g → ProfiniteSurfaceGroupLocal.PreAll α β (ClosedSurfaceTowers.nil F) →
    l ≠ p → ∀ (A : OpenSubgroup F) (Φ : Subgroup (MulAut F)),
    (∀ φ ∈ Φ, Continuous φ ∧ ∀ f : F, φ f ∈ A ↔ f ∈ A) →
    (∀ φ ∈ Φ, ∀ M : OpenSubgroup F, M ≤ A → ∃ j : ℕ, ∃ a ∈ A, ∀ f ∈ A,
      (φ ^ p ^ j) f * (a * f * a⁻¹)⁻¹ ∈ M) →
    ∀ (s : ℕ) (B : Fin s → Subgroup F) (M0 : OpenSubgroup F),
    (∀ i : Fin s, B i ≤ A ∧ IsClosed (B i : Set F)) → Nle M0 A → HasPrimePowerIndex l M0 A →
    (∀ i : Fin s, ¬ ∃ z ∈ A, B i ≤ Subgroup.zpowers z ⊔ (M0 : Subgroup F)) →
    ∃ (M : OpenSubgroup F) (c : F), Nle M A ∧ HasPrimePowerIndex l M A ∧ M ≤ M0 ∧
      (∀ φ ∈ Φ, ∀ f : F, φ f ∈ M ↔ f ∈ M) ∧ c ∈ A ∧ c ∉ M ∧ c ^ l ∈ M ∧
      (∀ f ∈ A, f * c * f⁻¹ * c⁻¹ ∈ M) ∧ (∀ φ ∈ Φ, φ c * c⁻¹ ∈ M) ∧
      ∀ i : Fin s, c ∈ B i ⊔ (M : Subgroup F)

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
