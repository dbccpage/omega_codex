import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.GroupStatements

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def CurveLiftActsInner : Prop := ∀ (l n : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (D : HE.Datum K)
    (L₁ A₁ : Type) [Field L₁] [Field A₁] [Algebra (AlgebraicClosure D.Om) L₁] [Algebra L₁ A₁]
    (S₁ : Fin n → HPlace (AlgebraicClosure D.Om) L₁)
    (al : towerGaloisGroup₂ (AlgebraicClosure D.Om) L₁ A₁ l (Set.range S₁) ≃ₜ* π.ker)
    (H : Subgroup (HE.GK K)) (Z : Finset L₁),
    IntermediateField.adjoin (AlgebraicClosure D.Om) (Z : Set L₁) = ⊤ →
    (∀ g₁ ∈ H, ∀ gt : AlgebraicClosure D.Om ≃+* AlgebraicClosure D.Om,
      (∀ x : D.Om, gt (algebraMap _ _ x) = algebraMap _ _ (g₁ • x)) →
      ∃ gh, IsCompatibleLift l n π S₁ al g₁ gt gh ∧ ∀ z ∈ Z, gh (algebraMap L₁ _ z) = algebraMap L₁ _ z) →
    ∀ e : E, π e ∈ H → (∀ y : D.Om, π e • y = y) → actsInnerOn π.ker e

def CurveGroupFinGenProL : Prop := ∀ (p l n g : ℕ) (K : Type) [Field K], p.Prime → l.Prime → p ≠ l →
    CharP (HE.Cl K) p → ∀ (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin n → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A g S →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E),
    IsClosed (F : Set E) → Nonempty (towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* F) → isFinGenProL l F

def ConjugationKeepsCuspClasses : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker)
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
    ∀ D : HE.Datum K, D.PL = PL → IsLinkedDatumAllGenera p l n g π c PL D →
    ∀ (w : E) (i : Fin n), ∃ f : π.ker,
      (fun z : π.ker => w * (z : E) * w⁻¹) '' ((Subgroup.zpowers (c i)).topologicalClosure : Set π.ker) =
      (fun z : π.ker => (f : E) * z * (f : E)⁻¹) '' ((Subgroup.zpowers (c i)).topologicalClosure : Set π.ker)

def FamilyFrobeniusLifts : Prop := ∀ (p l n : ℕ) (K : Type) [Field K], p.Prime → l.Prime → p ≠ l →
    CharP (HE.Cl K) p → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))
    (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p),
    IsCurveFamily p l n π c PL C Gla ze → ∀ s ∈ PL, ∀ (g : HE.GK K) (d r : ℕ), HE.Fr p g s d → 1 ≤ r →
    ∀ h : HE.act (g ^ r) s = s,
    ∃ ph : twT (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)) ≃+*
        twT (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)),
      (∀ x : C.L s, ph (algebraMap _ _ x) = algebraMap _ _ (C.tr (g ^ r) s s h x)) ∧
      twFrob (p ^ (d * r)) ph ∧ KeepsS l (C.S s) ph

def MarkedCurvesMatch : Prop := ∀ (p l n g : ℕ) (K : Type) [Field K], p.Prime → l.Prime → p ≠ l →
    CharP (HE.Cl K) p →
    ∀ (L A L' A' : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
      [Field L'] [Field A'] [Algebra (kF (K := K) p) L'] [Algebra L' A']
      (S : Fin n → HPlace (kF (K := K) p) L) (S' : Fin n → HPlace (kF (K := K) p) L'),
    IsHyperbolicCurveData (kF (K := K) p) L A g S → IsHyperbolicCurveData (kF (K := K) p) L' A' g S' →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E), F.Normal →
    ∀ (c : Fin n → F) (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* F)
      (al' : towerGaloisGroup₂ (kF (K := K) p) L' A' l (Set.range S') ≃ₜ* F),
    IsInertiaMarking F c l S al → IsInertiaMarking F c l S' al' →
    ∀ (Q : ℕ) (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S))
      (ps : twT (kF (K := K) p) L' A' l (Set.range S') ≃+* twT (kF (K := K) p) L' A' l (Set.range S')),
    twFrob Q ph → twFrob Q ps → KeepsS l S ph → KeepsS l S' ps →
    ∀ (e e' w f : E), f ∈ F → MarkingIntertwinesConj F l S ph al e → MarkingIntertwinesConj F l S' ps al' e' →
    (∀ i, ∃ f' : F,
      (fun z : F => w * (z : E) * w⁻¹) '' ((Subgroup.zpowers (c i)).topologicalClosure : Set F) =
      (fun z : F => (f' : E) * z * (f' : E)⁻¹) '' ((Subgroup.zpowers (c i)).topologicalClosure : Set F)) →
    (∀ x ∈ F, e * x * e⁻¹ = (f * (w * e' * w⁻¹)) * x * (f * (w * e' * w⁻¹))⁻¹) →
    ∃ φ : L' ≃+* L,
      (∀ x : kF (K := K) p, ∃ y : kF (K := K) p, φ (algebraMap _ _ x) = algebraMap _ _ y) ∧
      (∀ y : kF (K := K) p, ∃ x : kF (K := K) p, φ.symm (algebraMap _ _ y) = algebraMap _ _ x) ∧
      ∀ i, (S i).1 = (S' i).1.comap φ.symm.toRingHom

end HR
end G
end PadicSections
