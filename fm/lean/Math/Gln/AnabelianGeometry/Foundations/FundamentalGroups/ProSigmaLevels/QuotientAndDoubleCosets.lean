import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.LabelledLevels

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def IsCuspLabellingChoice {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group E'] [TopologicalSpace E']
    [IsTopologicalGroup E'] {K : Type} [Field K] {n : ℕ} (π : E →* HE.GK K) (c : Fin n → π.ker)
    (N : Subgroup E) (q : E →* E') (F : Subgroup E') (nN : ℕ) (cN : Fin nN → F)
    (ix : Fin nN → Fin n) (w : Fin nN → π.ker) : Prop :=
    (∀ j, (Subgroup.zpowers (cN j)).topologicalClosure.map F.subtype =
      ((N ⊓ π.ker) ⊓ MulAut.conj ((w j : π.ker) : E) • (Subgroup.zpowers (c (ix j))).topologicalClosure.map π.ker.subtype).map q) ∧
    (∀ (i : Fin n) (x : π.ker), ∃! j, ix j = i ∧ ∃ a ∈ N ⊓ π.ker, ∃ z ∈ (Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype,
      (x : E) = a * ((w j : π.ker) : E) * z)

def LevelQuotientGroup : Prop :=
  ∀ (l : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (N : Subgroup E) [N.Normal], IsOpen (N : Set E) →
  ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E')
    (_ : T2Space E') (_ : TotallyDisconnectedSpace E') (q : E →* E') (π' : E' →* HE.GK K),
    Continuous q ∧ Function.Surjective q ∧ q.ker = ProPrimeResidualSubgroup l (N ⊓ π.ker) ∧ π'.comp q = π ∧ Continuous π' ∧
    Function.Surjective π'

def DoubleCosetCuspLabels : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] (π : E →* HE.GK K), Continuous π → ∀ (c : Fin n → π.ker) (N : Subgroup E) [N.Normal],
    IsOpen (N : Set E) → ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E']
    (q : E →* E'), Continuous q →
  ∃ (nN : ℕ) (cN : Fin nN → (N ⊓ π.ker).map q) (ix : Fin nN → Fin n) (w : Fin nN → π.ker),
    1 ≤ nN ∧ IsCuspLabellingChoice π c N q ((N ⊓ π.ker).map q) nN cN ix w

def LevelCentralizerTrivial : Prop :=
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
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
    [T2Space E'] [TotallyDisconnectedSpace E'] (q : E →* E') (π' : E' →* HE.GK K),
    Continuous q → Function.Surjective q → q.ker = ProPrimeResidualSubgroup l (N ⊓ π.ker) → π'.comp q = π → Continuous π' →
    Function.Surjective π' →
  ∀ x ∈ π'.ker, (∀ y ∈ (N ⊓ π.ker).map q, x * y = y * x) → x = 1

def LevelCurveHurwitzGenus : Prop :=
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
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
    [T2Space E'] [TotallyDisconnectedSpace E'] (q : E →* E') (π' : E' →* HE.GK K),
    Continuous q → Function.Surjective q → q.ker = ProPrimeResidualSubgroup l (N ⊓ π.ker) → π'.comp q = π → Continuous π' →
    Function.Surjective π' →
  ∀ (nN : ℕ) (cN : Fin nN → (N ⊓ π.ker).map q) (ix : Fin nN → Fin n) (w : Fin nN → π.ker),
    1 ≤ nN → IsCuspLabellingChoice π c N q ((N ⊓ π.ker).map q) nN cN ix w →
  ∃ (gN : ℕ), ((2 * gN : ℤ) - 2 + nN = ((N ⊓ π.ker).subgroupOf π.ker).index * ((2 * g : ℤ) - 2 + n)) ∧
  ∃ (Ga0 : Subgroup E') (S₀' : Set (ValuationSubring K))
    (PL' : Set (ValuationSubring (HE.Cl K))) (LY AY : Type) (_ : Field LY) (_ : Field AY) (_ : Algebra (HE.Cl K) LY) (_ : Algebra LY AY)
    (SY : Fin nN → HPlace (HE.Cl K) LY) (alY : towerGaloisGroup₂ (HE.Cl K) LY AY l (Set.range SY) ≃ₜ* (N ⊓ π.ker).map q)
    (mAY : Ga0.map π' → LY ≃+* LY),
    PL' ⊆ PL ∧ TowerLiftExistence.CuspPermutationHypotheses p l nN gN π' ((N ⊓ π.ker).map q) Ga0 cN S₀' PL' SY alY mAY

theorem sigmaLevelCurve_of_steps (h1 : LevelQuotientGroup) (hL : DoubleCosetCuspLabels) (hR : LevelCentralizerTrivial) (h4 : LevelCurveHurwitzGenus) :
    SigmaLevelCurve := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat N _ hN
  obtain ⟨E', _, _, _, _, _, _, q, π', hqc, hqs, hqk, hqπ, hπc, hπ's⟩ := h1 l K E π hπ hπs N hN
  obtain ⟨nN, cN, ix, w, hnN, hW⟩ := hL n hn K E π hπ c N hN E' q hqc
  obtain ⟨gN, hH, Ga0, S₀', PL', LY, AY, _, _, _, _, SY, alY, mAY, hPL', hI⟩ :=
    h4 p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat N hN E' q π'
      hqc hqs hqk hqπ hπc hπ's nN cN ix w hnN hW
  have hRig := hR p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat N hN E' q π'
      hqc hqs hqk hqπ hπc hπ's
  exact ⟨E', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, q, π', hqc, hqs,
    hqk, hqπ, hπc, hπ's, (N ⊓ π.ker).map q, Ga0, nN, gN, cN, S₀', PL', LY, AY, inferInstance, inferInstance,
    inferInstance, inferInstance, SY, alY, mAY, hnN, rfl, ⟨ix, w, hW.1, hW.2, hH, hRig⟩, hPL', hI⟩

end ProSigmaTower
end G
end PadicSections
