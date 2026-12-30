import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.LabelledLevels

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def QuotientCurveLevelMap : Prop :=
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
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E']
    [TotallyDisconnectedSpace E'] (q : E →* E') (π' : E' →* HE.GK K),
    Continuous q → Function.Surjective q → q.ker = ProPrimeResidualSubgroup l (N ⊓ π.ker) → π'.comp q = π → Continuous π' →
    Function.Surjective π' →
  ∀ (F Ga0 : Subgroup E') (nN gN : ℕ) (cN : Fin nN → F) (S₀' : Set (ValuationSubring K))
    (PL' : Set (ValuationSubring (HE.Cl K))) (LY AY : Type) [Field LY] [Field AY] [Algebra (HE.Cl K) LY] [Algebra LY AY]
    (SY : Fin nN → HPlace (HE.Cl K) LY) (alY : towerGaloisGroup₂ (HE.Cl K) LY AY l (Set.range SY) ≃ₜ* F)
    (mAY : Ga0.map π' → LY ≃+* LY),
    1 ≤ nN → F = (N ⊓ π.ker).map q → IsLevelCuspLabelling π c g N q π' F nN gN cN → PL' ⊆ PL → TowerLiftExistence.CuspPermutationHypotheses p l nN gN π' F Ga0 cN S₀' PL' SY alY mAY →
    (∀ e, ∃ th, TowerLiftExistence.IsCompatibleTowerAutomorphism (L := LY) (A := AY) l π' F SY alY e th ∧
      ∀ th', TowerLiftExistence.IsCompatibleTowerAutomorphism l π' F SY alY e th' → th' = th) →
  ∃ (LN AN : Type) (_ : Field LN) (_ : Field AN) (_ : Algebra (HE.Cl K) LN) (_ : Algebra LN AN)
    (SN : Fin n → HPlace (HE.Cl K) LN), IsHyperbolicCurveData (HE.Cl K) LN AN g SN ∧
  ∃ mAN : HE.GK K → LN ≃+* LN, IsBaseCurveSolution (A := AN) l π c SN mAN ∧
    ∃ f : sigmaGaloisGroup (HE.Cl K) LN AN Si (Set.range SN) →* π.ker ⧸ N.subgroupOf π.ker, CuspInertiaSurjections π c Si SN mAN N f

def NoModelBaseCurveTransport : Prop :=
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
  ∀ (LN AN : Type) [Field LN] [Field AN] [Algebra (HE.Cl K) LN] [Algebra LN AN] (SN : Fin n → HPlace (HE.Cl K) LN),
    IsHyperbolicCurveData (HE.Cl K) LN AN g SN → ∀ mAN : HE.GK K → LN ≃+* LN, IsBaseCurveSolution (A := AN) l π c SN mAN →
  ∀ (N : Subgroup E) [N.Normal], IsOpen (N : Set E) →
    (∃ f : sigmaGaloisGroup (HE.Cl K) LN AN Si (Set.range SN) →* π.ker ⧸ N.subgroupOf π.ker, CuspInertiaSurjections π c Si SN mAN N f) →
    ∃ f : sigmaGaloisGroup (HE.Cl K) L A Si (Set.range S) →* π.ker ⧸ N.subgroupOf π.ker, CuspInertiaSurjections π c Si S mA N f

theorem level_noModel_of_quotientCurve_transport (h6 : QuotientCurveLevelMap) (hT : NoModelBaseCurveTransport) : SigmaLevelWithoutModel := by
  intro p l n g Si hp hl hpl hSi hlSi hpSi hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat
    L A _ _ _ _ S hCv mA hBa hm N _ hN E' _ _ _ _ _ _ q π' hqc hqs hqk hqπ hπc hπ's F Ga0 nN gN cN S₀' PL' LY AY _ _ _ _
    SY alY mAY hnN hF hLab hPL' hI h5
  obtain ⟨LN, AN, _, _, _, _, SN, hCN, mAN, hBN, hf⟩ :=
    h6 p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat N hN E' q π' hqc hqs
      hqk hqπ hπc hπ's F Ga0 nN gN cN S₀' PL' LY AY SY alY mAY hnN hF hLab hPL' hI h5
  exact hT p l n g Si hp hl hpl hSi hlSi hpSi hn ka K hK E π hπ hπs hfg c S₀ hS₀ hInn PL hPL hDen hDat L A S hCv mA hBa hm
    LN AN SN hCN mAN hBN N hN hf

end ProSigmaTower
end G
end PadicSections
