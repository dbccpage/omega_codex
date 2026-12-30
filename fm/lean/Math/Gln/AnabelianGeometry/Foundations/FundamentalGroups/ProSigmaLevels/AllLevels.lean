import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.BaseCurve
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.PermutationStatement

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def ProPrimeResidualSubgroup {E : Type} [Group E] [TopologicalSpace E] (l : ℕ) (N : Subgroup E) : Subgroup E :=
  ⨅ (U : Subgroup E) (_ : U ≤ N ∧ (U.subgroupOf N).Normal ∧ IsOpen ((U.subgroupOf N : Set N)) ∧
    ∃ a : ℕ, (U.subgroupOf N).index = l ^ a), U

def LevelQuotientStructure : Prop :=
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
  ∀ (N : Subgroup E) [N.Normal], IsOpen (N : Set E) →
  ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E')
    (_ : T2Space E') (_ : TotallyDisconnectedSpace E') (q : E →* E') (π' : E' →* HE.GK K),
    Continuous q ∧ Function.Surjective q ∧ q.ker = ProPrimeResidualSubgroup l (N ⊓ π.ker) ∧ π'.comp q = π ∧ Continuous π' ∧
    Function.Surjective π' ∧
  ∃ (F Ga0 : Subgroup E') (nN gN : ℕ) (cN : Fin nN → F) (S₀' : Set (ValuationSubring K))
    (PL' : Set (ValuationSubring (HE.Cl K))) (LY AY : Type) (_ : Field LY) (_ : Field AY) (_ : Algebra (HE.Cl K) LY) (_ : Algebra LY AY)
    (SY : Fin nN → HPlace (HE.Cl K) LY) (alY : towerGaloisGroup₂ (HE.Cl K) LY AY l (Set.range SY) ≃ₜ* F)
    (mAY : Ga0.map π' → LY ≃+* LY),
    1 ≤ nN ∧ F = (N ⊓ π.ker).map q ∧ PL' ⊆ PL ∧ TowerLiftExistence.CuspPermutationHypotheses p l nN gN π' F Ga0 cN S₀' PL' SY alY mAY

def LevelMapNoModel : Prop :=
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
    IsHyperbolicCurveData (HE.Cl K) L A g S → ∀ mA : HE.GK K → L ≃+* L, IsBaseCurveSolution (A := A) l π c S mA → ¬ CurveSolutionUniqueness.HasModel p L S →
  ∀ (N : Subgroup E) [N.Normal], IsOpen (N : Set E) →
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (q : E →* E') (π' : E' →* HE.GK K),
    Continuous q → Function.Surjective q → q.ker = ProPrimeResidualSubgroup l (N ⊓ π.ker) → π'.comp q = π → Continuous π' →
    Function.Surjective π' →
  ∀ (F Ga0 : Subgroup E') (nN gN : ℕ) (cN : Fin nN → F) (S₀' : Set (ValuationSubring K))
    (PL' : Set (ValuationSubring (HE.Cl K))) (LY AY : Type) [Field LY] [Field AY] [Algebra (HE.Cl K) LY] [Algebra LY AY]
    (SY : Fin nN → HPlace (HE.Cl K) LY) (alY : towerGaloisGroup₂ (HE.Cl K) LY AY l (Set.range SY) ≃ₜ* F)
    (mAY : Ga0.map π' → LY ≃+* LY),
    1 ≤ nN → F = (N ⊓ π.ker).map q → PL' ⊆ PL → TowerLiftExistence.CuspPermutationHypotheses p l nN gN π' F Ga0 cN S₀' PL' SY alY mAY →
    (∀ e, ∃ th, TowerLiftExistence.IsCompatibleTowerAutomorphism (L := LY) (A := AY) l π' F SY alY e th ∧
      ∀ th', TowerLiftExistence.IsCompatibleTowerAutomorphism l π' F SY alY e th' → th' = th) →
    ∃ f : sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S) →* π.ker ⧸ N.subgroupOf π.ker, CuspInertiaSurjections π c Si S mA N f

def LevelMapWithModel : Prop :=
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
  ∀ (N : Subgroup E) [N.Normal], IsOpen (N : Set E) →
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (q : E →* E') (π' : E' →* HE.GK K),
    Continuous q → Function.Surjective q → q.ker = ProPrimeResidualSubgroup l (N ⊓ π.ker) → π'.comp q = π → Continuous π' →
    Function.Surjective π' →
  ∀ (F Ga0 : Subgroup E') (nN gN : ℕ) (cN : Fin nN → F) (S₀' : Set (ValuationSubring K))
    (PL' : Set (ValuationSubring (HE.Cl K))) (LY AY : Type) [Field LY] [Field AY] [Algebra (HE.Cl K) LY] [Algebra LY AY]
    (SY : Fin nN → HPlace (HE.Cl K) LY) (alY : towerGaloisGroup₂ (HE.Cl K) LY AY l (Set.range SY) ≃ₜ* F)
    (mAY : Ga0.map π' → LY ≃+* LY),
    1 ≤ nN → F = (N ⊓ π.ker).map q → PL' ⊆ PL → TowerLiftExistence.CuspPermutationHypotheses p l nN gN π' F Ga0 cN S₀' PL' SY alY mAY →
    (∀ e, ∃ th, TowerLiftExistence.IsCompatibleTowerAutomorphism (L := LY) (A := AY) l π' F SY alY e th ∧
      ∀ th', TowerLiftExistence.IsCompatibleTowerAutomorphism l π' F SY alY e th' → th' = th) →
    ∃ f : sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S) →* π.ker ⧸ N.subgroupOf π.ker, CuspInertiaSurjections π c Si S mA N f

def BaseCurveCount : Prop :=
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
    IsHyperbolicCurveData (HE.Cl K) L A g S → ∀ mA : HE.GK K → L ≃+* L, IsBaseCurveSolution (A := A) l π c S mA →
    ∀ m : ℕ, Cardinal.mk (OpIdx (sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S)) m) ≤ Cardinal.mk (OpIdx π.ker m)

theorem sigmaFiniteLevelsWithCount_of_quotient_cases (hB : SigmaBaseCurve) (hA : LevelQuotientStructure) (h5 : TowerLiftExistence.ExistsUniqueTowerAutomorphism) (hNo : LevelMapNoModel) (hMo : LevelMapWithModel)
    (hC : BaseCurveCount) : SigmaFiniteLevelsWithCount := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
  obtain ⟨L, A, _, _, _, _, S, hCv, mA, hBa⟩ :=
    hB p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
  have hcnt := hC p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
    L A S hCv mA hBa
  refine ⟨L, A, inferInstance, inferInstance, inferInstance, inferInstance, S, hCv, mA, hBa.1, ?_, hcnt⟩
  intro N _ hN
  obtain ⟨E', _, _, _, _, _, _, q, π', hqc, hqs, hqk, hqπ, hπc, hπ's, F, Ga0, nN, gN, cN, S₀', PL', LY, AY, _, _, _, _,
    SY, alY, mAY, hnN, hF, hPL', hI⟩ :=
    hA p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat N hN
  have h5' := h5 p l nN gN hp hl hpl hnN ka K hK E' π' hπc hπ's F Ga0 cN S₀' PL' LY AY SY alY mAY hI
  by_cases hm : CurveSolutionUniqueness.HasModel p L S
  · exact hMo p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat L A S hCv mA
      hBa hm hcnt N hN E' q π' hqc hqs hqk hqπ hπc hπ's F Ga0 nN gN cN S₀' PL' LY AY SY alY mAY hnN hF hPL' hI h5'
  · exact hNo p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat L A S hCv mA
      hBa hm N hN E' q π' hqc hqs hqk hqπ hπc hπ's F Ga0 nN gN cN S₀' PL' LY AY SY alY mAY hnN hF hPL' hI h5'

end ProSigmaTower
end G
end PadicSections
