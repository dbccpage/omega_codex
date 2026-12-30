import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

def HigherLevelClassIdentity : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]), (∃ i, i ≠ i0) → IsMarkedProLGroup l D x ch → ∀ j, 2 ≤ j →
  ∀ (B P : D ≃ₜ* D) (Q : ℕ) (G : I → D), ExistsConjugatorAtDepth x i0 j B → (∀ i, P (x i) = G i * x i ^ Q * (G i)⁻¹) →
    ExistsConjugatorAtDepth x i0 j (P.symm.trans (B.symm.trans P)) →
  ∀ (V : Subgroup D), V.Normal → ∀ n : ℕ, (∀ w : D, w ^ n ∈ V) → (n : ℤ) ∣ (Q : ℤ) ^ j - 1 →
    ∃ g : I → D, ConjugatorsAgreeModCentralTerm x i0 j (B.trans (P.symm.trans (B.symm.trans P))) g ∧
      ∀ i, g i * (g i0)⁻¹ ∈ ClosedLowerCentralTerm D (j + 1) ⊔ V

end AutFiltrationInduction
end G
end PadicSections
