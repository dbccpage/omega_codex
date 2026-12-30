import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.LevelWithCount

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def ModelPassesToSecondCurve : Prop :=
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
    (∀ m : ℕ, Cardinal.mk (OpIdx (sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S)) m) ≤ Cardinal.mk (OpIdx π.ker m)) →
  ∀ (LN AN : Type) [Field LN] [Field AN] [Algebra (HE.Cl K) LN] [Algebra LN AN] (SN : Fin n → HPlace (HE.Cl K) LN),
    IsHyperbolicCurveData (HE.Cl K) LN AN g SN → ∀ mAN : HE.GK K → LN ≃+* LN, IsBaseCurveSolution (A := AN) l π c SN mAN → ¬ CurveSolutionUniqueness.HasModel p LN SN →
    (∀ m : ℕ, Cardinal.mk (OpIdx (sigmaGaloisGroup (HE.Cl K) LN AN Si (Set.range SN)) m) ≤ Cardinal.mk (OpIdx π.ker m)) →
  False

def ModelDeckSurjection : Prop :=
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
    (∀ m : ℕ, Cardinal.mk (OpIdx (sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S)) m) ≤ Cardinal.mk (OpIdx π.ker m)) →
  ∀ (LN AN : Type) [Field LN] [Field AN] [Algebra (HE.Cl K) LN] [Algebra LN AN] (SN : Fin n → HPlace (HE.Cl K) LN),
    IsHyperbolicCurveData (HE.Cl K) LN AN g SN → ∀ mAN : HE.GK K → LN ≃+* LN, IsBaseCurveSolution (A := AN) l π c SN mAN → CurveSolutionUniqueness.HasModel p LN SN →
    (∀ m : ℕ, Cardinal.mk (OpIdx (sigmaGaloisGroup (HE.Cl K) LN AN Si (Set.range SN)) m) ≤ Cardinal.mk (OpIdx π.ker m)) →
  ∃ φ : sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S) →* sigmaGaloisGroup (HE.Cl K) LN AN Si (Set.range SN),
    Continuous φ ∧ Function.Surjective φ ∧
    (∀ i, ∃ W : sigmaTowerPlace (HE.Cl K) L A Si (Set.range S), twOverSet (HE.Cl K) L {S i} _ W.1) ∧
    (∀ i (W : sigmaTowerPlace (HE.Cl K) L A Si (Set.range S)), twOverSet (HE.Cl K) L {S i} _ W.1 →
      ∃ W' : sigmaTowerPlace (HE.Cl K) LN AN Si (Set.range SN), twOverSet (HE.Cl K) LN {SN i} _ W'.1 ∧
        (sigmaPlaceStabilizer W).map φ = sigmaPlaceStabilizer W') ∧
    ∀ (g₁ : HE.GK K) (gh : sgT (HE.Cl K) L A Si (Set.range S) ≃+* sgT (HE.Cl K) L A Si (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ gh' : sgT (HE.Cl K) LN AN Si (Set.range SN) ≃+* sgT (HE.Cl K) LN AN Si (Set.range SN),
        (∀ x : LN, gh' (algebraMap LN _ x) = algebraMap LN _ (mAN g₁ x)) ∧
        ∀ σ σ', isSigmaConj gh σ σ' → isSigmaConj gh' (φ σ) (φ σ')

section Comp

variable {K : Type} [Field K] {L A LN AN : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
  [Field LN] [Field AN] [Algebra (HE.Cl K) LN] [Algebra LN AN]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem exists_place_map_sigmaPlaceStabilizer {n : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker) (Si : Set ℕ)
    (S : Fin n → HPlace (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)
    (SN : Fin n → HPlace (HE.Cl K) LN) (mAN : HE.GK K → LN ≃+* LN) (N : Subgroup E) [N.Normal]
    (f' : sigmaGaloisGroup (HE.Cl K) LN AN Si (Set.range SN) →* π.ker ⧸ N.subgroupOf π.ker) (hf' : CuspInertiaSurjections π c Si SN mAN N f')
    (φ : sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S) →* sigmaGaloisGroup (HE.Cl K) LN AN Si (Set.range SN))
    (hc : Continuous φ) (hs : Function.Surjective φ)
    (hW : ∀ i, ∃ W : sigmaTowerPlace (HE.Cl K) L A Si (Set.range S), twOverSet (HE.Cl K) L {S i} _ W.1)
    (hI : ∀ i (W : sigmaTowerPlace (HE.Cl K) L A Si (Set.range S)), twOverSet (HE.Cl K) L {S i} _ W.1 →
      ∃ W' : sigmaTowerPlace (HE.Cl K) LN AN Si (Set.range SN), twOverSet (HE.Cl K) LN {SN i} _ W'.1 ∧
        (sigmaPlaceStabilizer W).map φ = sigmaPlaceStabilizer W')
    (hG : ∀ (g₁ : HE.GK K) (gh : sgT (HE.Cl K) L A Si (Set.range S) ≃+* sgT (HE.Cl K) L A Si (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ gh' : sgT (HE.Cl K) LN AN Si (Set.range SN) ≃+* sgT (HE.Cl K) LN AN Si (Set.range SN),
        (∀ x : LN, gh' (algebraMap LN _ x) = algebraMap LN _ (mAN g₁ x)) ∧
        ∀ σ σ', isSigmaConj gh σ σ' → isSigmaConj gh' (φ σ) (φ σ')) :
    CuspInertiaSurjections π c Si S mA N (f'.comp φ) := by
  obtain ⟨h1, h2, _, h4, h5⟩ := hf'
  refine ⟨h1.comp hc, h2.comp hs, hW, ?_, ?_⟩
  · intro i W hWi
    obtain ⟨W', hW', hst⟩ := hI i W hWi
    obtain ⟨x, hx⟩ := h4 i W' hW'
    exact ⟨x, by rw [← Subgroup.map_map, hst, hx]⟩
  · intro g₁ gh hgh
    obtain ⟨gh', hgh', hcj⟩ := hG g₁ gh hgh
    obtain ⟨e, he, hR⟩ := h5 g₁ gh' hgh'
    exact ⟨e, he, fun σ σ' hσ x x' hx hx' => hR (φ σ) (φ σ') (hcj σ σ' hσ) x x' hx hx'⟩

end Comp

theorem transportWithModelBothCounts_of_surjection (hNo : ModelPassesToSecondCurve) (hM : ModelDeckSurjection) : TransportWithModelBothCounts := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
    L A _ _ _ _ S hCv mA hBa hm hcnt LN AN _ _ _ _ SN hCN mAN hBN hcN N _ hN hf
  obtain ⟨f', hf'⟩ := hf
  by_cases hmN : CurveSolutionUniqueness.HasModel p LN SN
  · obtain ⟨φ, hc, hs, hW, hI, hG⟩ := hM p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL
      hPL hDen hDat L A S hCv mA hBa hm hcnt LN AN SN hCN mAN hBN hmN hcN
    exact ⟨f'.comp φ, exists_place_map_sigmaPlaceStabilizer π c Si S mA SN mAN N f' hf' φ hc hs hW hI hG⟩
  · exact (hNo p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL
      hPL hDen hDat L A S hCv mA hBa hm hcnt LN AN SN hCN mAN hBN hmN hcN).elim

theorem sigmaLevelWithModel_of_surjection (h6 : QuotientCurveLevelMap) (hNo : ModelPassesToSecondCurve) (hM : ModelDeckSurjection) (hC : BaseCurveCount) :
    SigmaLevelWithModel :=
  sigmaLevelWithModel_of_bothCounts h6 (transportWithModelBothCounts_of_surjection hNo hM) hC

end ProSigmaTower
end G
end PadicSections
