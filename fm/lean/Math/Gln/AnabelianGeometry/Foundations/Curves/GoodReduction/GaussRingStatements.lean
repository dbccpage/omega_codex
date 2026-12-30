import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.StableRing
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReductionRankOne.Part06
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Exhaustion
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.CofinalLayers
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.FiniteLayerStatements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Main

noncomputable section

namespace PadicSections
namespace G
namespace GoodReductionOverClosure

open B TowerReductionStatements

def ClosureAlgebraicOverFG : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∃ s : Finset (HE.Cl K), Algebra.IsAlgebraic (Subfield.closure (s : Set (HE.Cl K))) (HE.Cl K)

def ClosureValuationRingRankOne : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → GrdRankOne u

def GroupHypothesisOverClosure : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S → HasCurveCyclicQuotientCounts (HE.Cl K) L A l g S

def InertiaOrbitOffFiniteSet : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∃ S₀ : Set (ValuationSubring K), S₀.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → HR.InO (HE.Cl K) L A l S u

def GaussRingStableOnTower : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ t : L, IsSeparatingTranscendental₂ (K := K) t →
  ∃ S₀ : Set (ValuationSubring K), S₀.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ →
    (∃ W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), GaussT l _ u t W) ∧
    ∀ W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), GaussT l _ u t W → IsGaloisStableTowerValuation W

def ReducedTowerOverConstants₂ : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L), HR.IsHyperbolicCurveData (HE.Cl K) L A g S →
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ →
  ∀ W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S)), TowerValuationLiesOver u W → IsGaloisStableTowerValuation W →
    HasReducedTowerAt l n g (HE.Cl K) L A S u W →
    ∃ (L' A' : Type) (_ : Field L') (_ : Field A') (_ : Algebra (HR.kF (K := K) p) L') (_ : Algebra L' A')
      (S' : Fin n → HPlace (HR.kF (K := K) p) L')
      (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
      (be : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* towerGaloisGroup₂ (HR.kF (K := K) p) L' A' l (Set.range S')),
      IsGoodTowerReduction p l g S W S' r be

end GoodReductionOverClosure
end G
end PadicSections

namespace PadicSections
namespace G
namespace GoodReductionOverClosure

open B TowerReductionStatements

theorem uniq_holds : StableValuationUnique :=
  grdOne2Uniq_of towerExhaustedByFiniteLayers_holds grdOne2Cof_holds grdOne2R5_holds (grdOne2Stab_of grdOne2StabF_holds)

theorem over_of_gauss {K L A : Type} [Field K] [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    {l n : ℕ} {S : Fin n → HPlace (HE.Cl K) L} {u : ValuationSubring (HE.Cl K)} {t : L}
    {W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S))} (h : GaussT l _ u t W) :
    TowerValuationLiesOver u W := fun c => h.1 c

theorem goodReduction_almost_all_of_gauss_stable (hCl : ClosureAlgebraicOverFG) (hR1 : ClosureValuationRingRankOne) (hG : GroupHypothesisOverClosure) (hI : InertiaOrbitOffFiniteSet)
    (hS : GaussRingStableOnTower) (hT : ReducedTowerOverConstants₂) : GaussRingUniqueExtension₂ := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK L A _ _ _ _ S hC t ht
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  obtain ⟨S₁, hS₁, hIn⟩ := hI p l n g hp hl hpl hn ka K hK L A S hC
  obtain ⟨S₂, hS₂, hGa⟩ := hS p l n g hp hl hpl hn ka K hK L A S hC t ht
  have hfin := hCl p hp ka K hK
  have hGrp := hG p l n g hp hl hpl hn ka K hK L A S hC
  refine ⟨S₁ ∪ S₂, hS₁.union hS₂, fun u hu hb => ?_⟩
  have hb1 : HE.below u ∉ S₁ := fun h => hb (Or.inl h)
  have hb2 : HE.below u ∉ S₂ := fun h => hb (Or.inr h)
  have hInO := hIn u hu hb1
  have hro := hR1 p hp ka K hK u hu
  obtain ⟨⟨Wt, hWt⟩, hSt⟩ := hGa u hu hb2
  obtain ⟨W₀, hov, hkeep, hrest⟩ := towerGoodReductionWithCounts_holds p l n g hp hl hpl (HE.Cl K) L A hfin S hC hGrp u hInO
  have hst0 : IsGaloisStableTowerValuation W₀ := by
    intro σ y
    have hk : GrdKeeps u σ.toRingEquiv := ⟨fun x => ⟨x, σ.commutes _⟩, fun c => ⟨c, σ.commutes _, Iff.rfl⟩⟩
    have hk' : GrdKeeps u σ.toRingEquiv.symm := ⟨fun x => ⟨x, σ.symm.commutes _⟩,
      fun c => ⟨c, σ.symm.commutes _, Iff.rfl⟩⟩
    have e := hkeep σ.toRingEquiv hk hk'
    have h3 : σ y ∈ W₀ ↔ y ∈ W₀.comap σ.toRingEquiv.toRingHom := by
      rw [ValuationSubring.mem_comap]; rfl
    rw [h3, e]
  have huq : ∀ W', GaussT l _ u t W' → W' = W₀ := fun W' hW' =>
    uniq_holds (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny) p l n g hp hl hpl (HE.Cl K) L A hfin S hC hGrp u hro
      hInO W' W₀ (over_of_gauss hW') (hSt W' hW') hov hst0
  have hW0 : GaussT l _ u t W₀ := by rw [← huq Wt hWt]; exact hWt
  obtain ⟨L', A', i1, i2, i3, i4, S', r, be, hR⟩ :=
    hT p l n g hp hl hpl hn ka K hK L A S hC u hu W₀ hov hst0 hrest
  exact ⟨W₀, hW0, huq, L', A', i1, i2, i3, i4, S', r, be, hR⟩

end GoodReductionOverClosure
end G
end PadicSections
