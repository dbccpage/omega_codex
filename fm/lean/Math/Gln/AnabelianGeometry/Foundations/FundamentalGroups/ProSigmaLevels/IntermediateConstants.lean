import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.DoubleCosetAction


noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

abbrev intermediateFieldConstAlgebra (k L A : Type) [Field k] [Field L] [Field A] [Algebra k L] [Algebra L A] (LY : IntermediateField L A) :
    Algebra k LY := ((algebraMap L LY).comp (algebraMap k L)).toAlgebra

def LevelTowerHurwitzCount : Prop :=
  ∀ (p l n g : ℕ) (Si : Set ℕ), p.Prime → l.Prime → p ≠ l → (∀ q ∈ Si, q.Prime) → l ∈ Si → p ∉ Si → 1 ≤ n →
  ∀ (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π → IsTopologicallyFinitelyGenerated π.ker →
  ∀ (c : Fin n → π.ker) (k L A : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field L] [Field A] [Algebra k L] [Algebra L A]
    (S : Fin n → HPlace k L), IsHyperbolicCurveData k L A g S →
  ∀ al : sigmaGaloisGroup k L A Si (Set.range S) ≃ₜ* π.ker, IsSigmaMarking π.ker c Si S al →
  ∀ (N : Subgroup E) [N.Normal], IsOpen (N : Set E) →
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
    [T2Space E'] [TotallyDisconnectedSpace E'] (q : E →* E') (π' : E' →* HE.GK K),
    Continuous q → Function.Surjective q → q.ker = ProPrimeResidualSubgroup l (N ⊓ π.ker) → π'.comp q = π → Continuous π' →
    Function.Surjective π' →
  ∀ (nN : ℕ) (cN : Fin nN → ((N ⊓ π.ker).map q)) (ix : Fin nN → Fin n) (w : Fin nN → π.ker),
    1 ≤ nN → IsCuspLabellingChoice π c N q ((N ⊓ π.ker).map q) nN cN ix w →
  ∃ gN : ℕ, ((2 * gN : ℤ) - 2 + nN = ((N ⊓ π.ker).subgroupOf π.ker).index * ((2 * g : ℤ) - 2 + n)) ∧
    ∀ (Q : ℕ) (P : E' → Prop),
      (∃ ph : sgT k L A Si (Set.range S) ≃+* sgT k L A Si (Set.range S), isSigmaFrobenius Q ph ∧ ∃ e : E, P (q e) ∧ SigmaMarkingIntertwines π.ker Si S ph al e) →
      TowerLiftExistence.LocalDatumPermutingCusps k ((N ⊓ π.ker).map q) π'.ker nN gN l Q cN P

def LevelGaloisCoverTower : Prop :=
  ∀ (p l n g : ℕ) (Si : Set ℕ), p.Prime → l.Prime → p ≠ l → (∀ q ∈ Si, q.Prime) → l ∈ Si → p ∉ Si → 1 ≤ n →
  ∀ (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π → IsTopologicallyFinitelyGenerated π.ker →
  ∀ (c : Fin n → π.ker) (k L A : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field L] [Field A] [Algebra k L] [Algebra L A]
    (S : Fin n → HPlace k L), IsHyperbolicCurveData k L A g S →
  ∀ al : sigmaGaloisGroup k L A Si (Set.range S) ≃ₜ* π.ker, IsSigmaMarking π.ker c Si S al →
  ∀ (N : Subgroup E) [N.Normal], IsOpen (N : Set E) →
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E']
    [T2Space E'] [TotallyDisconnectedSpace E'] (q : E →* E') (π' : E' →* HE.GK K),
    Continuous q → Function.Surjective q → q.ker = ProPrimeResidualSubgroup l (N ⊓ π.ker) → π'.comp q = π → Continuous π' →
    Function.Surjective π' →
  ∀ (nN : ℕ) (cN : Fin nN → ((N ⊓ π.ker).map q)) (ix : Fin nN → Fin n) (w : Fin nN → π.ker),
    1 ≤ nN → IsCuspLabellingChoice π c N q ((N ⊓ π.ker).map q) nN cN ix w →
  ∃ LY : IntermediateField L A, FiniteDimensional L LY ∧ IsGalois L LY ∧
    Module.finrank L LY = ((N ⊓ π.ker).subgroupOf π.ker).index ∧ IsSigmaNumber Si (Module.finrank L LY) ∧
    twUnramOff k L A (Set.range S) LY ∧
  letI := intermediateFieldConstAlgebra k L A LY
  ∃ SY : Fin nN → HPlace k LY, (∀ j, (SY j).1.comap (algebraMap L LY) = (S (ix j)).1) ∧
    (∀ (i : Fin n) (W : ValuationSubring LY), W.comap (algebraMap L LY) = (S i).1 → ∃! j, ix j = i ∧ (SY j).1 = W) ∧
  ∃ alY : towerGaloisGroup₂ k LY A l (Set.range SY) ≃ₜ* ((N ⊓ π.ker).map q), IsInertiaMarking ((N ⊓ π.ker).map q) cN l SY alY ∧
    (∀ x ∈ π'.ker, ∃ ps : twT k LY A l (Set.range SY) ≃+* twT k LY A l (Set.range SY),
      (∀ a : k, ps (algebraMap LY _ (algebraMap k LY a)) = algebraMap LY _ (algebraMap k LY a)) ∧
      (∀ y : LY, ∃ z : LY, ps (algebraMap LY _ y) = algebraMap LY _ z) ∧
      (∀ y : LY, ∃ z : LY, ps.symm (algebraMap LY _ y) = algebraMap LY _ z) ∧
      (∀ W : ValuationSubring (twT k LY A l (Set.range SY)),
        twOverSet k LY (Set.range SY) _ W ↔ twOverSet k LY (Set.range SY) _ (W.comap ps.toRingHom)) ∧
      MarkingIntertwinesConj ((N ⊓ π.ker).map q) l SY ps alY x) ∧
    (∀ (Q : ℕ) (P : E' → Prop),
      (∃ ph : sgT k L A Si (Set.range S) ≃+* sgT k L A Si (Set.range S), isSigmaFrobenius Q ph ∧ ∃ e : E, P (q e) ∧ SigmaMarkingIntertwines π.ker Si S ph al e) →
      ∃ ph' : twT k LY A l (Set.range SY) ≃+* twT k LY A l (Set.range SY), twFrob Q ph' ∧ ∃ e' : E', P e' ∧ MarkingIntertwinesConj ((N ⊓ π.ker).map q) l SY ph' alY e')

def SigmaCoverTameHurwitz : Prop :=
  ∀ (p n g : ℕ) (Si : Set ℕ), p.Prime → p ∉ Si → 1 ≤ n →
  ∀ (k L A : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field L] [Field A] [Algebra k L] [Algebra L A]
    (S : Fin n → HPlace k L), IsHyperbolicCurveData k L A g S →
  ∀ (LY : IntermediateField L A), FiniteDimensional L LY → IsGalois L LY → IsSigmaNumber Si (Module.finrank L LY) →
    twUnramOff k L A (Set.range S) LY →
  letI := intermediateFieldConstAlgebra k L A LY
  ∀ (nN : ℕ) (ix : Fin nN → Fin n) (SY : Fin nN → HPlace k LY), (∀ j, (SY j).1.comap (algebraMap L LY) = (S (ix j)).1) ∧
    (∀ (i : Fin n) (W : ValuationSubring LY), W.comap (algebraMap L LY) = (S i).1 → ∃! j, ix j = i ∧ (SY j).1 = W) →
  ∃ gN : ℕ, ((2 * gN : ℤ) - 2 + nN = (Module.finrank L LY : ℤ) * ((2 * g : ℤ) - 2 + n)) ∧ IsHyperbolicCurveData k LY A gN SY

theorem levelTowerHurwitzCount_of_tower_of_hurwitz (hT : LevelGaloisCoverTower) (hH : SigmaCoverTameHurwitz) : LevelTowerHurwitzCount := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn K _ E _ _ _ _ _ _ π hπ hπs hfg c k L A _ _ _ _ _ _ _ S hCv al hMk N _ hN
    E' _ _ _ _ _ _ q π' hqc hqs hqk hqπ hπc hπ's nN cN ix w hnN hW
  obtain ⟨LY, hfd, hgal, hdeg, hsi, hun, SY, hSY1, hSY2, alY, hMY, hGeo, hFr⟩ :=
    hT p l n g Si hp hl hpl hSi hlSi hpSi hn K E π hπ hπs hfg c k L A S hCv al hMk N hN E' q π' hqc hqs hqk hqπ hπc hπ's
      nN cN ix w hnN hW
  obtain ⟨gN, hHu, hCY⟩ := hH p n g Si hp hpSi hn k L A S hCv LY hfd hgal hsi hun nN ix SY ⟨hSY1, hSY2⟩
  refine ⟨gN, by rw [hHu, hdeg], fun Q P hQ => ?_⟩
  exact ⟨LY, A, inferInstance, inferInstance, intermediateFieldConstAlgebra k L A LY, inferInstance, SY, hCY, alY, hMY, hGeo, hFr Q P hQ⟩

end ProSigmaTower
end G
end PadicSections
