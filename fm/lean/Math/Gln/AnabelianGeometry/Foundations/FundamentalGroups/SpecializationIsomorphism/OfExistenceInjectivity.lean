import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationIsomorphism.Homomorphism

noncomputable section

namespace PadicSections
namespace G
namespace HR

def EveryDeckElementReduces : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (D : HE.Datum K)
    (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
    (pi : RR →+* HE.Cl K) (O : ValuationSubring (AlgebraicClosure D.Om)) (pt : O →+* HE.Cl K),
    GaussReductionHypotheses p l n ka K E π c S PL D aU t i0 al RR pi O pt →
    ∀ (W : ValuationSubring (MarkedLineTower l (aStar n t))) (r : W →+* MarkedLineTower l (aBar O pt t)), IsGaussTowerReduction W r →
    ∀ σ : MarkedLineGaloisGroup l (aStar n t), ∃ τ, IsDeckReduction W r σ τ

def ReductionSectionInjective : Prop := ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (D : HE.Datum K)
    (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p))
    (t : Fin n → Option D.Om) (i0 : ℕ) (al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker) (RR : ValuationSubring D.Om)
    (pi : RR →+* HE.Cl K) (O : ValuationSubring (AlgebraicClosure D.Om)) (pt : O →+* HE.Cl K),
    GaussReductionHypotheses p l n ka K E π c S PL D aU t i0 al RR pi O pt →
    ∀ (W : ValuationSubring (MarkedLineTower l (aStar n t))) (r : W →+* MarkedLineTower l (aBar O pt t)), IsGaussTowerReduction W r →
    ∀ g : MarkedLineGaloisGroup l (aBar O pt t) →* MarkedLineGaloisGroup l (aStar n t), Continuous g → (∀ τ, IsDeckReduction W r (g τ) τ) →
      Function.Injective g

theorem deckReductionProperties_of_reduces_of_injective (hE : EveryDeckElementReduces) (hG : ReductionSectionInjective) : DeckReductionPropertiesHold := by
  intro p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL D aU t i0 al RR pi O pt hC W r h5
  obtain ⟨ht, hcW, hc, hker, hkeep, hin⟩ := h5
  exact deckReductionSection_parts (O := O) (pt := pt) ht hc hcW hker hkeep hin
    (hE p l n ka K E π c S PL D aU t i0 al RR pi O pt hC W r ⟨ht, hcW, hc, hker, hkeep, hin⟩)
    (hG p l n ka K E π c S PL D aU t i0 al RR pi O pt hC W r ⟨ht, hcW, hc, hker, hkeep, hin⟩)

end HR
end G
end PadicSections
