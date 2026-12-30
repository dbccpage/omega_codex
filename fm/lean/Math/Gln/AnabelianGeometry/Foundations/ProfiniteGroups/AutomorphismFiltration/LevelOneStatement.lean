import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

def LevelOneCharacterIdentity : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [T2Space D] (I : Type) [Finite I] [DecidableEq I] (x : I → D) (i0 : I)
    (ch : I → D →* Multiplicative ℤ_[l]), (∃ i, i ≠ i0) → IsMarkedProLGroup l D x ch →
  ∀ (B P : D ≃ₜ* D) (Q : ℕ) (G : I → D), ExistsConjugatorAtDepth x i0 1 B → (∀ i, P (x i) = G i * x i ^ Q * (G i)⁻¹) →
    ExistsConjugatorAtDepth x i0 1 (P.symm.trans (B.symm.trans P)) →
    ∃ fB g : I → D, ConjugatorsAgreeModCentralTerm x i0 1 B fB ∧ ConjugatorsAgreeModCentralTerm x i0 1 (B.trans (P.symm.trans (B.symm.trans P))) g ∧
      ∀ i m m', m ≠ i → m' ≠ i →
        Multiplicative.toAdd (ch i (g m * (g m')⁻¹)) =
          (1 - (Q : ℤ_[l])) * Multiplicative.toAdd (ch i (fB m * (fB m')⁻¹))

end AutFiltrationInduction
end G
end PadicSections
