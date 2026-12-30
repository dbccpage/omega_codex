import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def SigmaFiniteLevels : Prop :=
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
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin n → HPlace (HE.Cl K) L), IsHyperbolicCurveData (HE.Cl K) L A g S ∧
  ∃ mA : HE.GK K → L ≃+* L, IsCurveGaloisAction S mA ∧ SolvesEveryFiniteLevel (A := A) π c Si S mA

def SigmaOpenSubgroupCount : Prop :=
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
    IsHyperbolicCurveData (HE.Cl K) L A g S → ∀ mA : HE.GK K → L ≃+* L, IsCurveGaloisAction S mA → SolvesEveryFiniteLevel (A := A) π c Si S mA →
    ∀ m : ℕ, Cardinal.mk (OpIdx (sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S)) m) ≤ Cardinal.mk (OpIdx π.ker m)

def SigmaDeckCompact : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (Si : Set ℕ) (S : Set (HPlace k L)),
    CompactSpace (sigmaGaloisGroup k L A Si S) ∧ T2Space (sigmaGaloisGroup k L A Si S)

def SigmaLimitIso : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → IsTopologicallyFinitelyGenerated π.ker →
  ∀ (c : Fin n → π.ker) (Si : Set ℕ) (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
    (S : Fin n → HPlace (HE.Cl K) L) [CompactSpace (sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S))]
    [T2Space (sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S))] (mA : HE.GK K → L ≃+* L), IsCurveGaloisAction S mA →
    SolvesEveryFiniteLevel (A := A) π c Si S mA →
    (∀ m : ℕ, Cardinal.mk (OpIdx (sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S)) m) ≤ Cardinal.mk (OpIdx π.ker m)) →
  ∃ al : sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S) ≃ₜ* π.ker, IsSigmaMarking π.ker c Si S al ∧
    ∀ (g₁ : HE.GK K) (gh : sgT (HE.Cl K) L A Si (Set.range S) ≃+* sgT (HE.Cl K) L A Si (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ e : E, π e = g₁ ∧ SigmaMarkingIntertwines π.ker Si S gh al e

theorem sigmaMarkedIso_of_levels_count_compact_limit (hLev : SigmaFiniteLevels) (hCnt : SigmaOpenSubgroupCount) (hCpt : SigmaDeckCompact) (hLim : SigmaLimitIso) : ProSigmaCurveRealization := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
  obtain ⟨L, A, _, _, _, _, S, hC, mA, hG, hV⟩ :=
    hLev p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
  have hN := hCnt p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
    L A S hC mA hG hV
  obtain ⟨h1, h2⟩ := hCpt (HE.Cl K) L A Si (Set.range S)
  obtain ⟨al, hM, hR⟩ := hLim n K E π hπ hfg c Si L A S mA hG hV hN
  exact ⟨L, A, inferInstance, inferInstance, inferInstance, inferInstance, S, hC, al, hM, mA, hG.1, hG.2.1, hG.2.2.1,
    hG.2.2.2, hR⟩

end ProSigmaTower
end G
end PadicSections

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def SigmaFiniteLevelsWithCount : Prop :=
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
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin n → HPlace (HE.Cl K) L), IsHyperbolicCurveData (HE.Cl K) L A g S ∧
  ∃ mA : HE.GK K → L ≃+* L, IsCurveGaloisAction S mA ∧ SolvesEveryFiniteLevel (A := A) π c Si S mA ∧
    ∀ m : ℕ, Cardinal.mk (OpIdx (sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S)) m) ≤ Cardinal.mk (OpIdx π.ker m)

theorem sigmaMarkedIso_of_levelsWithCount_compact_limit (hLev : SigmaFiniteLevelsWithCount) (hCpt : SigmaDeckCompact) (hLim : SigmaLimitIso) : ProSigmaCurveRealization := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
  obtain ⟨L, A, _, _, _, _, S, hC, mA, hG, hV, hN⟩ :=
    hLev p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
  obtain ⟨h1, h2⟩ := hCpt (HE.Cl K) L A Si (Set.range S)
  obtain ⟨al, hM, hR⟩ := hLim n K E π hπ hfg c Si L A S mA hG hV hN
  exact ⟨L, A, inferInstance, inferInstance, inferInstance, inferInstance, S, hC, al, hM, mA, hG.1, hG.2.1, hG.2.2.1,
    hG.2.2.2, hR⟩

def SigmaTowerSingletonEq : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ), l.Prime →
    ∀ S : Set (HPlace k L), sgT k L A {l} S = twT k L A l S

end ProSigmaTower
end G
end PadicSections
