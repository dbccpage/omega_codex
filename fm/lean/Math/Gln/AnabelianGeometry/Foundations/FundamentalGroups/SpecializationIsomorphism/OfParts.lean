import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

section VECut

variable (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
  (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
  (PL : Set (ValuationSubring (HE.Cl K))) (D : HE.Datum K)
  (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
  (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
  (pi : RR →+* HE.Cl K) (O : ValuationSubring (AlgebraicClosure D.Om)) (pt : O →+* HE.Cl K)

def GaussReductionHypotheses : Prop :=
  Hyps p l n π c PL ka S ∧ D.PL = PL ∧ HE.DensityEvaluationRootConditions p l D ∧ LinkB p l n π c PL D aU t i0 al ∧
    IsEquivariantLocalSpecialization D RR pi ∧ IsSpecializationPlace D RR pi O pt ∧ PtNorm (aBar O pt t)

variable {p l n ka K E π c S PL D aU t i0 al RR pi O pt}

def IsGaussTowerReduction (W : ValuationSubring (MarkedLineTower l (aStar n t))) (r : W →+* MarkedLineTower l (aBar O pt t)) : Prop :=
  (∃ h : tM l (aStar n t) ∈ W, r ⟨_, h⟩ = tM l (aBar O pt t)) ∧
  (∀ x : AlgebraicClosure D.Om, cM l (aStar n t) x ∈ W ↔ x ∈ O) ∧
  (∀ (x : AlgebraicClosure D.Om) (h : x ∈ O) (h' : cM l (aStar n t) x ∈ W),
    r ⟨_, h'⟩ = cM l (aBar O pt t) (pt ⟨x, h⟩)) ∧
  (∀ x : W, r x = 0 ↔ x ∈ IsLocalRing.maximalIdeal W) ∧
  (∀ (σ : MarkedLineGaloisGroup l (aStar n t)) (x : MarkedLineTower l (aStar n t)), σ x ∈ W ↔ x ∈ W) ∧
  ∀ σ : MarkedLineGaloisGroup l (aStar n t), (∀ (x : MarkedLineTower l (aStar n t)) (hx : x ∈ W) (h' : σ x ∈ W),
    r ⟨_, h'⟩ = r ⟨x, hx⟩) → σ = 1

def IsReductionEquivariant (W : ValuationSubring (MarkedLineTower l (aStar n t))) (r : W →+* MarkedLineTower l (aBar O pt t))
    (β : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* MarkedLineGaloisGroup l (aBar O pt t)) : Prop :=
  ∀ (σ : MarkedLineGaloisGroup l (aStar n t)) (x : MarkedLineTower l (aStar n t)) (hx : x ∈ W) (h' : σ x ∈ W),
    r ⟨_, h'⟩ = β σ (r ⟨x, hx⟩)

def IsFaithfulDeckReductionIso (W : ValuationSubring (MarkedLineTower l (aStar n t))) (r : W →+* MarkedLineTower l (aBar O pt t))
    (β : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* MarkedLineGaloisGroup l (aBar O pt t)) : Prop :=
  IsReductionEquivariant W r β ∧ ∀ τ : MarkedLineGaloisGroup l (aBar O pt t), (∀ x : W, τ (r x) = r x) → τ = 1

end VECut

def GaussValuationInertiaTrivial : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (D : HE.Datum K)
    (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
    (pi : RR →+* HE.Cl K) (O : ValuationSubring (AlgebraicClosure D.Om)) (pt : O →+* HE.Cl K),
    GaussReductionHypotheses p l n ka K E π c S PL D aU t i0 al RR pi O pt →
    ∃ (W : ValuationSubring (MarkedLineTower l (aStar n t))) (r : W →+* MarkedLineTower l (aBar O pt t)), IsGaussTowerReduction W r

def DeckReductionIsomorphism : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (D : HE.Datum K)
    (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
    (pi : RR →+* HE.Cl K) (O : ValuationSubring (AlgebraicClosure D.Om)) (pt : O →+* HE.Cl K),
    GaussReductionHypotheses p l n ka K E π c S PL D aU t i0 al RR pi O pt →
    ∀ (W : ValuationSubring (MarkedLineTower l (aStar n t))) (r : W →+* MarkedLineTower l (aBar O pt t)), IsGaussTowerReduction W r →
    ∃ β : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* MarkedLineGaloisGroup l (aBar O pt t), IsFaithfulDeckReductionIso W r β

def MarkingTransfersUnderReduction : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (D : HE.Datum K)
    (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
    (pi : RR →+* HE.Cl K) (O : ValuationSubring (AlgebraicClosure D.Om)) (pt : O →+* HE.Cl K),
    GaussReductionHypotheses p l n ka K E π c S PL D aU t i0 al RR pi O pt →
    ∀ (W : ValuationSubring (MarkedLineTower l (aStar n t))) (r : W →+* MarkedLineTower l (aBar O pt t))
      (β : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* MarkedLineGaloisGroup l (aBar O pt t)), IsGaussTowerReduction W r → IsFaithfulDeckReductionIso W r β →
    Mark π.ker c l (aBar O pt t) (β.symm.trans al)

def TowerAutLiftsThroughReduction : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (D : HE.Datum K)
    (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
    (pi : RR →+* HE.Cl K) (O : ValuationSubring (AlgebraicClosure D.Om)) (pt : O →+* HE.Cl K),
    GaussReductionHypotheses p l n ka K E π c S PL D aU t i0 al RR pi O pt →
    ∀ (W : ValuationSubring (MarkedLineTower l (aStar n t))) (r : W →+* MarkedLineTower l (aBar O pt t))
      (β : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* MarkedLineGaloisGroup l (aBar O pt t)), IsGaussTowerReduction W r → IsFaithfulDeckReductionIso W r β →
    ∀ (g : HE.GK K) (gh : MarkedLineTower l (aBar O pt t) ≃+* MarkedLineTower l (aBar O pt t)), FixesLineCoordinate l _ gh →
      (∀ x : HE.Cl K, gh (cM l _ x) = cM l _ (g x)) →
      ∃ gh' : MarkedLineTower l (aStar n t) ≃+* MarkedLineTower l (aStar n t), FixesLineCoordinate l _ gh' ∧
        (∀ y : AlgebraicClosure D.Om, ∃ y', gh' (cM l (aStar n t) y) = cM l (aStar n t) y') ∧
        (∀ x : D.Om, gh' (cM l (aStar n t) (algebraMap D.Om _ x)) =
          cM l (aStar n t) (algebraMap D.Om _ (g • x))) ∧
        ∃ δ : MarkedLineGaloisGroup l (aBar O pt t), ∀ τ τ', twIsConj gh τ τ' →
          twIsConj gh' (β.symm τ) (β.symm (δ * τ' * δ⁻¹))

theorem gaussReductionDeckIso_of_parts (h5 : GaussValuationInertiaTrivial) (h6 : DeckReductionIsomorphism) (h6M : MarkingTransfersUnderReduction) (h7 : TowerAutLiftsThroughReduction) : GaussReductionDeckIso := by
  intro p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy D aU t i0 al RR pi hDP hR hL hP O pt hV hN
  have hC : GaussReductionHypotheses p l n ka K E π c S PL D aU t i0 al RR pi O pt := ⟨hy, hDP, hR, hL, hP, hV, hN⟩
  obtain ⟨W, r, h5o⟩ := h5 p l n ka K E π c S PL D aU t i0 al RR pi O pt hC
  obtain ⟨β, h6o⟩ := h6 p l n ka K E π c S PL D aU t i0 al RR pi O pt hC W r h5o
  exact ⟨β, h6M p l n ka K E π c S PL D aU t i0 al RR pi O pt hC W r β h5o h6o,
    h7 p l n ka K E π c S PL D aU t i0 al RR pi O pt hC W r β h5o h6o⟩

end HR
end G
end PadicSections
