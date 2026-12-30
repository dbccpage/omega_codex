import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.TowerIsomorphism
import Gln.AnabelianGeometry.Foundations.FieldTheory.TowerTransport.ExtensionToTowers

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def ModelCurveIso : Prop :=
  ∀ (p l n g : ℕ) (Si : Set ℕ), p.Prime → l.Prime → p ≠ l → (∀ q ∈ Si, q.Prime) → l ∈ Si → p ∉ Si → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π → IsTopologicallyFinitelyGenerated π.ker →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → InertiaInnerOutside π S₀ →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) → IsDensePlaceSet p PL →
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L A)
      (S : Fin n → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A g S ∧
    ∃ al : sigmaGaloisGroup (kF (K := K) p) L A Si (Set.range S) ≃ₜ* π.ker, IsSigmaMarking π.ker c Si S al ∧
    ∃ ph : sgT (kF (K := K) p) L A Si (Set.range S) ≃+* sgT (kF (K := K) p) L A Si (Set.range S),
      isSigmaFrobenius (p ^ d) ph ∧ ∃ e : E, HE.Fr p (π e) u d ∧ SigmaMarkingIntertwines π.ker Si S ph al e) →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L),
    IsHyperbolicCurveData (HE.Cl K) L A g S → ∀ mA : HE.GK K → L ≃+* L, IsBaseCurveSolution (A := A) l π c S mA → CurveSolutionUniqueness.HasModel p L S →
  ∀ (LN AN : Type) [Field LN] [Field AN] [Algebra (HE.Cl K) LN] [Algebra LN AN] (SN : Fin n → HPlace (HE.Cl K) LN),
    IsHyperbolicCurveData (HE.Cl K) LN AN g SN → ∀ mAN : HE.GK K → LN ≃+* LN, IsBaseCurveSolution (A := AN) l π c SN mAN → CurveSolutionUniqueness.HasModel p LN SN →
  ∃ thL : L ≃+* LN, PreservesConstants (K := K) thL ∧ (∀ i, (SN i).1 = (S i).1.comap thL.symm.toRingHom) ∧
    ∀ (g₁ : HE.GK K) (y : L), thL (mA g₁ y) = mAN g₁ (thL y)

theorem modelTowerIso_of_modelCurveIso (h : ModelCurveIso) : ModelTowerIso := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
    L A _ _ _ _ S hCv mA hBa hm hcnt LN AN _ _ _ _ SN hCN mAN hBN hmN hcN
  obtain ⟨thL, hk, hS, hmA⟩ := h p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat L A S hCv mA hBa hm LN AN SN hCN mAN hBN hmN
  obtain ⟨Th, hTh⟩ := curveIsoExtendsToTowers_holds K n g Si L A S hCv LN AN SN hCN thL hk hS
  have hTs := galConjMulEquiv_symm thL Th hTh
  refine ⟨thL, hk, hS, Th, hTh, fun g₁ gh hgh => ⟨RingEquiv.refl _, fun τ x => rfl, fun x => ?_⟩⟩
  change Th (gh (Th.symm (algebraMap LN _ x))) = _
  rw [hTs, hgh, hTh, hmA, RingEquiv.apply_symm_apply]

theorem modelDeckSurjection_of_curveIso (h : ModelCurveIso) : ModelDeckSurjection :=
  modelDeckSurjection_of_towerIso (modelTowerIso_of_modelCurveIso h)

end ProSigmaTower
end G
end PadicSections
