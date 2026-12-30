import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Statements

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace SolutionOverOpenNormalSubgroup

open B OpenSubgroupUniqueness

variable (p l n g : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (H : Subgroup (HE.GK K)) (π : E →* HE.GK K) (c : Fin n → π.ker)
  (PL : Set (ValuationSubring (HE.Cl K)))

def FrH : Prop :=
  ∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ g₀ : HE.GK K, HE.Fr p g₀ u d ∧
    ∀ f : ℕ, 1 ≤ f → g₀ ^ f ∈ H → (∀ f', 1 ≤ f' → f' < f → g₀ ^ f' ∉ H) →
      ExistsMarkedCurveWithFrobenius (HR.kF (K := K) p) π.ker n g l (p ^ (d * f)) c (fun e => HE.Fr p (π e) u (d * f))

def HasCurveSolutionOverSubgroup : Prop :=
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S ∧
  ∃ al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker, HR.IsInertiaMarking π.ker c l S al ∧
  ∃ mA : H → L ≃+* L,
    (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
    (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L ((g₁ : HE.GK K) x)) ∧
    (∀ x : L, IsOpen {g₁ : H | mA g₁ x = x}) ∧
    (∀ g₁ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1) ∧
    ∀ (g₁ : H) (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ e : E, π e = g₁ ∧ HR.MarkingIntertwinesConj π.ker l S gh al e

end SolutionOverOpenNormalSubgroup

namespace SolutionOverOpenNormalSubgroup

open B

section RebC

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def MarkedCurveActionConclusion (k : Type) [Field k] (F : Subgroup E) (n g l : ℕ) (c : Fin n → F) (Γ : Type) [Group Γ]
    [TopologicalSpace Γ] (act : Γ → k ≃+* k) (P : Γ → E → Prop) : Prop :=
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra k L) (_ : Algebra L A)
    (S : Fin n → HPlace k L), HR.IsHyperbolicCurveData k L A g S ∧
  ∃ al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F, HR.IsInertiaMarking F c l S al ∧
  ∃ mA : Γ → L ≃+* L,
    (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
    (∀ g₁ (x : k), mA g₁ (algebraMap k L x) = algebraMap k L (act g₁ x)) ∧
    (∀ x : L, IsOpen {g₁ : Γ | mA g₁ x = x}) ∧
    (∀ g₁ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1) ∧
    ∀ (g₁ : Γ) (gh : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ e : E, P g₁ e ∧ HR.MarkingIntertwinesConj F l S gh al e

end RebC

def ConclusionConstantFieldTransport : Prop :=
  ∀ (k k' : Type) [Field k] [Field k'] (th : k ≃+* k') (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (F : Subgroup E) (n g l : ℕ) (c : Fin n → F) (Γ Γ' : Type) [Group Γ]
    [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] (J : Γ ≃ₜ* Γ') (act : Γ → k ≃+* k)
    (act' : Γ' → k' ≃+* k') (P : Γ → E → Prop) (P' : Γ' → E → Prop),
    (∀ γ x, act' (J γ) (th x) = th (act γ x)) → (∀ γ e, P' (J γ) e ↔ P γ e) →
    MarkedCurveActionConclusion k F n g l c Γ act P → MarkedCurveActionConclusion k' F n g l c Γ' act' P'

theorem hasCurveSolutionOverSubgroup_iff (l n g : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (H : Subgroup (HE.GK K)) (π : E →* HE.GK K) (c : Fin n → π.ker) :
    HasCurveSolutionOverSubgroup l n g H π c ↔ MarkedCurveActionConclusion (HE.Cl K) π.ker n g l c H (fun g₁ => (g₁ : HE.GK K).toRingEquiv)
      (fun g₁ e => π e = g₁) := Iff.rfl

end SolutionOverOpenNormalSubgroup

def LawHCore : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (H : Subgroup (HE.GK K)), IsOpen (H : Set (HE.GK K)) → H.Normal →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Set.range π = H →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → HR.InertiaInnerOutside π S₀ →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) → HR.IsDensePlaceSet p PL →
  SolutionOverOpenNormalSubgroup.FrH p l n g H π c PL → SolutionOverOpenNormalSubgroup.HasCurveSolutionOverSubgroup l n g H π c

def OpenNormalSubgroupImplication : Prop :=
  HR.LawGCore → OpenSubgroupUniqueness.HyperbolicSectionFirstStatement → OpenSubgroupUniqueness.ClosureIdentificationOverFixedField → OpenSubgroupUniqueness.GaloisGroupFixedFieldEmbedding → OpenSubgroupUniqueness.ValuationPullbackCompatibility → OpenSubgroupUniqueness.FinitelyManyPlacesAbove → OpenSubgroupUniqueness.HyperbolicSectionThirdStatement →
    OpenSubgroupUniqueness.AuxiliaryStatementTwentyFour → OpenSubgroupUniqueness.ConstantFieldIsoInvariance → SolutionOverOpenNormalSubgroup.ConclusionConstantFieldTransport → LawHCore

end G
end PadicSections
