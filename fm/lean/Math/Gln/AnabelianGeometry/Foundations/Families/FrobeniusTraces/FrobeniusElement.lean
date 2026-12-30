import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusTraces.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

def FamilyPlaceHasFrobenius : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (π : E →* HE.GK K)
    (c : Fin n → π.ker) (S : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))) (F : MarkedFamilyData p l n π),
    Hyps p l n π c PL ka S → IsGenusZeroFamilyData p l n π c PL F → ∀ m b, 1 ≤ m → 1 ≤ b → ∀ u ∈ PL,
      ∃ (d : ℕ) (g : HE.GK K), g ∈ F.Fm.Gla m b ∧ HE.Fr p g u d

end HR
end G
end PadicSections
