import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerStatement

noncomputable section

namespace PadicSections
namespace G

open B HR FrattiniFrame

variable {K : Type} [Field K] {p l n : ℕ} {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gp : Subgroup (HE.GK K)}

def VcTowUniq (T : VcTowG p l n K E0 π c0 S PL C Gp) : Prop :=
  ∀ (r : ℕ) (x : PlaceTuplePoints C (r + 1)) (al1 al2 : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr (r + 1)).ker)
    (ph1 ph2 : puncturedTowerField (l := l) C x.1 x.2.2 ≃+* puncturedTowerField (l := l) C x.1 x.2.2) (e1 e2 : T.E (r + 2)),
    T.Wt (r + 1) x al1 ph1 e1 → T.Wt (r + 1) x al2 ph2 e2 → T.pr (r + 1) e1 = T.pr (r + 1) e2 →
    (∃ al0 : puncturedTowerGaloisGroup (l := l) C x.1 (Fin.init x.2.2) ≃ₜ* (T.pr r).ker,
      (∀ σp σ, IsRes l σp σ → T.fil r (al1 σp) = al0 σ) ∧
      ∀ σp σ, IsRes l σp σ → T.fil r (al2 σp) = al0 σ) →
    ∃ j : (T.pr (r + 1)).ker, ∀ σ, al2 σ = towerKernelConjEquiv T (r + 1) (j : T.E (r + 2)) (al1 σ)

def virtualCurveTowerWitnessUnique : Prop :=
  WeilSchmidtFrobenius → ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))),
    p.Prime → l.Prime → p ≠ l → 1 ≤ n → Continuous π → Function.Surjective π → S.Finite →
    InertiaInnerOutside π S → (∀ u ∈ PL, HE.below u ∉ S) → IsDensePlaceSet p PL →
    ∀ (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
      (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p), IsCurveFamily p l n π c PL C Gla ze →
      ∃ T : VcTowG p l n K E π c S PL C (Gla 1 1), VcTowOutG T ∧ VcTowUniq T

theorem virtualCurveTower_of_witnessUnique (h : virtualCurveTowerWitnessUnique) : vcTowGSt := by
  intro hW p l n ka K _ _ _ _ _ hK E _ _ _ _ _ _ π c S PL h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 C Gla ze hF
  obtain ⟨T, hT, -⟩ := h hW p l n ka K hK E π c S PL h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 C Gla ze hF
  exact ⟨T, hT⟩

end G
end PadicSections

end
