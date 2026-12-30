import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

def CuspsAreConstants : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (D : HE.Datum K) (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker),
      D.PL = PL → HE.DensityEvaluationRootConditions p l D → LinkB p l n π c PL D aU t i0 al → (∃ io ch, HE.EmbeddingWithCharacters p l D io ch) →
    CompatibleCharacterDegree p l D → ∀ i, ∀ x ∈ t i, x ∈ HE.algebraicConstants p D

def SpecializationOfConstantCusps : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (D : HE.Datum K) (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker),
      D.PL = PL → HE.DensityEvaluationRootConditions p l D → LinkB p l n π c PL D aU t i0 al → (∃ io ch, HE.EmbeddingWithCharacters p l D io ch) →
    (∀ i, ∀ x ∈ t i, x ∈ HE.algebraicConstants p D) → HE.HasStableValuationRing D

theorem f3R_of (hA : CuspsAreConstants) (hB : SpecializationOfConstantCusps) : F3R := by
  intro p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy D hDP hR hL hK hDeg
  obtain ⟨aU, t, i0, al, hLB⟩ := (link_iff p l n π c PL D).1 hL
  exact hB p l n ka K E π c S PL hy D aU t i0 al hDP hR hLB hK
    (hA p l n ka K E π c S PL hy D aU t i0 al hDP hR hLB hK hDeg)

end HR
end G
end PadicSections
