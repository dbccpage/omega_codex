import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.CurveWithGaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.MarkedCurveGeneral

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace CurveSolutionUniqueness

open B

def IsMarkedCurveSolution (l g : ℕ) {n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (L A : Type) [Field L] [Field A]
    [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L) : Prop :=
  HR.IsHyperbolicCurveData (HE.Cl K) L A g S ∧ HR.IsInertiaMarking π.ker c l S al ∧ CurveWithGaloisAction.IsCompatibleGaloisAction S mA ∧
    ∀ (g₁ : HE.GK K) (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ e : E, π e = g₁ ∧ HR.MarkingIntertwinesConj π.ker l S gh al e

def HasModel (p : ℕ) {n : ℕ} {K : Type} [Field K] (L : Type) [Field L] [Algebra (HE.Cl K) L]
    (S : Fin n → HPlace (HE.Cl K) L) : Prop :=
  ∃ (L₁ : Type) (_ : Field L₁) (_ : Algebra (HR.kF (K := K) p) L₁) (jL : L₁ →+* L)
    (S₁ : Fin n → HPlace (HR.kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (HR.kF (K := K) p) (HR.kF (K := K) p).subtype L₁ jL S₁

def SolutionsDifferByFrobenius : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → HR.InertiaInnerOutside π S₀ →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) → HR.IsDensePlaceSet p PL →
    HR.FrG p l n g π c PL →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L),
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HE.Cl K) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HE.Cl K) L') (al' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S') ≃ₜ* π.ker)
    (mA' : HE.GK K → L' ≃+* L'),
  IsMarkedCurveSolution l g π c L A S al mA → IsMarkedCurveSolution l g π c L' A' S' al' mA' → ¬ HasModel p L S →
  ∃ (e : ℕ) (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L' A' l (Set.range S'))
    (thL : L ≃+* L'),
    ((∀ x : HE.Cl K, thL (algebraMap _ L x) = algebraMap _ L' (x ^ (p ^ e))) ∨
      (∀ x : HE.Cl K, thL (algebraMap _ L (x ^ (p ^ e))) = algebraMap _ L' x)) ∧
    (∀ y : L, th (algebraMap L _ y) = algebraMap L' _ (thL y)) ∧
    (∀ i, (S' i).1 = (S i).1.comap thL.symm.toRingHom) ∧
    (∃ f : π.ker, ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (σ' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
      (∀ x, σ' x = th (σ (th.symm x))) → ((al' σ' : π.ker) : E) = f * (al σ : E) * f⁻¹) ∧
    ∀ (g₁ : HE.GK K) (y : L), thL (mA g₁ y) = mA' g₁ (thL y)

end CurveSolutionUniqueness
end G
end PadicSections
