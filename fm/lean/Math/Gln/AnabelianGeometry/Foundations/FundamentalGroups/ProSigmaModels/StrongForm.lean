import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.PermutationStatement

noncomputable section

namespace PadicSections
namespace G
namespace ModelTowerLift

open B HR TowerLiftExistence

def T0 {K L A L₁ : Type} [Field K] [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] [Field L₁]
    {n l : ℕ} (S : Fin n → HPlace (HE.Cl K) L) (jL : L₁ →+* L) : Set (twT (HE.Cl K) L A l (Set.range S)) :=
  {y | ∃ P : Polynomial L₁, P ≠ 0 ∧ P.eval₂ ((algebraMap L (twT (HE.Cl K) L A l (Set.range S))).comp jL) y = 0}

def ExistsLiftPreservingModelTower : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
  ∀ (L₁ : Type) (_ : Field L₁) (_ : Algebra (HR.kF (K := K) p) L₁) (jL : L₁ →+* L)
    (S₁ : Fin n → HPlace (HR.kF (K := K) p) L₁),
    MarkedCurveModel.IsModelOverSubfield (HE.Cl K) L S (HR.kF (K := K) p) (HR.kF (K := K) p).subtype L₁ jL S₁ →
  ∀ e, ∃ th, IsCompatibleTowerAutomorphism (L := L) (A := A) l π F S al e th ∧ ∀ y, y ∈ T0 (A := A) (l := l) S jL ↔ th y ∈ T0 S jL

theorem liftWithModel_of_preservingModelTower (h : ExistsLiftPreservingModelTower) : CuspPermutationExistsWithModel := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs F Ga0 c S₀ PL L A _ _ _ _ S al mA hI hm e
  obtain ⟨L₁, i1, i2, jL, S₁, hmod⟩ := hm
  obtain ⟨th, hth, -⟩ := h p l n g hp hl hpl hn ka K hK E π hπ hπs F Ga0 c S₀ PL L A S al mA hI L₁ i1 i2 jL S₁ hmod e
  exact ⟨th, hth⟩

end ModelTowerLift
end G
end PadicSections
