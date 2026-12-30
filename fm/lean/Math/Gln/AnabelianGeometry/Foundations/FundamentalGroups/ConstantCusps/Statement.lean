import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

def FrobeniusPowersConjugateInOut : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (D : HE.Datum K) (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker),
      D.PL = PL → HE.DensityEvaluationRootConditions p l D → LinkB p l n π c PL D aU t i0 al → (∃ io ch, HE.EmbeddingWithCharacters p l D io ch) →
    CompatibleCharacterDegree p l D →
    ∃ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∀ S' : Set (ValuationSubring K), S'.Finite →
      ∃ u' ∈ PL, HE.below u' ∉ S' ∧ ∃ d' r r' : ℕ, HE.DegIs p u' d' ∧ 1 ≤ r ∧ 1 ≤ r' ∧ d * r = d' * r' ∧
        ∀ e e' : E, HE.Fr p (π e) u d → HE.Fr p (π e') u' d' → ∃ w : E, ∃ f ∈ π.ker, ∀ x ∈ π.ker,
          e ^ r * x * (e ^ r)⁻¹ = (f * (w * e' ^ r' * w⁻¹)) * x * (f * (w * e' ^ r' * w⁻¹))⁻¹

def ConjugationKeepsInertiaClasses : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ (D : HE.Datum K) (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
      (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker),
      D.PL = PL → HE.DensityEvaluationRootConditions p l D → LinkB p l n π c PL D aU t i0 al → (∃ io ch, HE.EmbeddingWithCharacters p l D io ch) →
    ∀ (w : E) (i : Fin n), ∃ f : π.ker,
      (fun z : π.ker => w * (z : E) * w⁻¹) '' ((Subgroup.zpowers (c i)).topologicalClosure : Set π.ker) =
      (fun z : π.ker => (f : E) * z * (f : E)⁻¹) '' ((Subgroup.zpowers (c i)).topologicalClosure : Set π.ker)

def NormedTuplesMatch : Prop := ∀ (p l n : ℕ) (K : Type) [Field K], p.Prime → l.Prime → p ≠ l → 3 ≤ n →
    CharP (HE.Cl K) p →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E), F.Normal →
    ∀ (c : Fin n → F) (a a' : Fin n → Option (kF (K := K) p)) (N : ℕ), 1 ≤ N → PtNorm a → PtNorm a' →
    (∀ i, Option.map (fun x => x ^ (p ^ N)) (a i) = a i) →
    (∀ i, Option.map (fun x => x ^ (p ^ N)) (a' i) = a' i) →
    ∀ (al : MarkedLineGaloisGroup l a ≃ₜ* F) (al' : MarkedLineGaloisGroup l a' ≃ₜ* F), Mark F c l a al → Mark F c l a' al' →
    ∀ (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (ps : MarkedLineTower l a' ≃+* MarkedLineTower l a'), FixesLineCoordinate l a ph → ActsAsPowOnConstants l a (p ^ N) ph →
      FixesLineCoordinate l a' ps → ActsAsPowOnConstants l a' (p ^ N) ps →
    ∀ (e e' w f : E), f ∈ F → Rel F l a ph al e → Rel F l a' ps al' e' →
      (∀ i, ∃ f' : F,
        (fun z : F => w * (z : E) * w⁻¹) '' ((Subgroup.zpowers (c i)).topologicalClosure : Set F) =
        (fun z : F => (f' : E) * z * (f' : E)⁻¹) '' ((Subgroup.zpowers (c i)).topologicalClosure : Set F)) →
      (∀ x ∈ F, e * x * e⁻¹ = (f * (w * e' * w⁻¹)) * x * (f * (w * e' * w⁻¹))⁻¹) →
      ∃ si : kF (K := K) p ≃+* kF (K := K) p, ∀ i, a' i = Option.map si (a i)

end HR
end G
end PadicSections
