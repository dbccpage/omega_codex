import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.InertiaCondition
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def CurveLinkData (l n g : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (D : HE.Datum K)
    (L₁ A₁ : Type) [Field L₁] [Field A₁] [Algebra (AlgebraicClosure D.Om) L₁] [Algebra L₁ A₁]
    (S₁ : Fin n → HPlace (AlgebraicClosure D.Om) L₁)
    (al : towerGaloisGroup₂ (AlgebraicClosure D.Om) L₁ A₁ l (Set.range S₁) ≃ₜ* π.ker) : Prop :=
  IsHyperbolicCurveData (AlgebraicClosure D.Om) L₁ A₁ g S₁ ∧ IsInertiaMarking π.ker c l S₁ al ∧
  (∀ (g₁ : HE.GK K) (gt : AlgebraicClosure D.Om ≃+* AlgebraicClosure D.Om),
    (∀ x : D.Om, gt (algebraMap _ _ x) = algebraMap _ _ (g₁ • x)) → ∃ gh, IsCompatibleLift l n π S₁ al g₁ gt gh) ∧
  ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧ ∃ Z : Finset L₁,
    IntermediateField.adjoin (AlgebraicClosure D.Om) (Z : Set L₁) = ⊤ ∧
    ∀ g₁ ∈ H, ∀ gt : AlgebraicClosure D.Om ≃+* AlgebraicClosure D.Om,
      (∀ x : D.Om, gt (algebraMap _ _ x) = algebraMap _ _ (g₁ • x)) →
      ∃ gh, IsCompatibleLift l n π S₁ al g₁ gt gh ∧ ∀ z ∈ Z, gh (algebraMap L₁ _ z) = algebraMap L₁ _ z

def ExistsConstantFieldPlace : Prop :=
  ∀ (p l : ℕ) (K : Type) [Field K] (D : HE.Datum K) (RR : ValuationSubring D.Om) (pi : RR →+* HE.Cl K),
    p.Prime → l.Prime → HE.OmAx l D → IsEquivariantLocalSpecialization D RR pi → ∃ O pt, IsSpecializationPlace D RR pi O pt

def OpenSubgroupLiftsFixFinite : Prop :=
  ∀ (p l : ℕ) (K : Type) [Field K] (D : HE.Datum K) (RR : ValuationSubring D.Om) (pi : RR →+* HE.Cl K)
    (O : ValuationSubring (AlgebraicClosure D.Om)) (pt : O →+* HE.Cl K),
    p.Prime → l.Prime → HE.OmAx l D → IsEquivariantLocalSpecialization D RR pi → IsSpecializationPlace D RR pi O pt →
    (∀ Y : Finset (AlgebraicClosure D.Om), ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧
      ∀ g ∈ H, ∃ gt : AlgebraicClosure D.Om ≃+* AlgebraicClosure D.Om,
        (∀ x : D.Om, gt (algebraMap _ _ x) = algebraMap _ _ (g • x)) ∧ (∀ y, gt y ∈ O ↔ y ∈ O) ∧
        (∀ y (h : y ∈ O) (h' : gt y ∈ O), pt ⟨gt y, h'⟩ = g (pt ⟨y, h⟩)) ∧ ∀ y ∈ Y, gt y = y) ∧
    ∀ (g : HE.GK K) (gt : AlgebraicClosure D.Om ≃+* AlgebraicClosure D.Om),
      (∀ x : D.Om, gt (algebraMap _ _ x) = algebraMap _ _ (g • x)) →
      ∀ y, {z | ∃ m : ℕ, (⇑gt)^[m] y = z}.Finite

def InertiaConditionForLinkedCurve : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
    ∀ (D : HE.Datum K), D.PL = PL → HE.OmAx l D → HE.EvAx p D →
    IsLinkedDatumAllGenera p l n g π c PL D →
    ∀ (L₁ A₁ : Type) [Field L₁] [Field A₁] [Algebra (AlgebraicClosure D.Om) L₁] [Algebra L₁ A₁]
      (S₁ : Fin n → HPlace (AlgebraicClosure D.Om) L₁)
      (al : towerGaloisGroup₂ (AlgebraicClosure D.Om) L₁ A₁ l (Set.range S₁) ≃ₜ* π.ker),
      CurveLinkData l n g π c D L₁ A₁ S₁ al →
    ∀ (RR : ValuationSubring D.Om) (pi : RR →+* HE.Cl K) (O : ValuationSubring (AlgebraicClosure D.Om))
      (pt : O →+* HE.Cl K), IsEquivariantLocalSpecialization D RR pi → IsSpecializationPlace D RR pi O pt → InO (AlgebraicClosure D.Om) L₁ A₁ l S₁ O

end HR
end G
end PadicSections
