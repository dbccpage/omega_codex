import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.QuotientAndDoubleCosets

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def LevelHurwitzCount : Prop :=
  ∀ (p l n g : ℕ) (Si : Set ℕ), p.Prime → l.Prime → p ≠ l → (∀ q ∈ Si, q.Prime) → l ∈ Si → p ∉ Si → 1 ≤ n →
  ∀ (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π → IsTopologicallyFinitelyGenerated π.ker →
  ∀ (c : Fin n → π.ker) (k L A : Type) [Field k] [Field L] [Field A] [Algebra k L] [Algebra L A]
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

def LevelKernelNormalFiniteIndex : Prop :=
  ∀ (l : ℕ) (K : Type) [Field K] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
    (π : E →* HE.GK K), Continuous π →
  ∀ (N : Subgroup E) [N.Normal], IsOpen (N : Set E) →
  ∀ (E' : Type) [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E'] (q : E →* E') (π' : E' →* HE.GK K),
    Continuous q → Function.Surjective q → q.ker = ProPrimeResidualSubgroup l (N ⊓ π.ker) → π'.comp q = π →
  ((N ⊓ π.ker).map q).Normal ∧ ((N ⊓ π.ker).map q) ≤ π'.ker ∧ IsClosed (((N ⊓ π.ker).map q) : Set E') ∧ (((N ⊓ π.ker).map q).subgroupOf π'.ker).FiniteIndex

def PermutesCuspLabelClasses : Prop :=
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
  ∀ (nN : ℕ) (cN : Fin nN → ((N ⊓ π.ker).map q)) (ix : Fin nN → Fin n) (w : Fin nN → π.ker),
    1 ≤ nN → IsCuspLabellingChoice π c N q ((N ⊓ π.ker).map q) nN cN ix w →
  (∀ (e : E') (i : Fin nN), ∃ (j : Fin nN) (f : ((N ⊓ π.ker).map q)),
      MulAut.conj e • ((Subgroup.zpowers (cN i)).topologicalClosure.map ((N ⊓ π.ker).map q).subtype) =
        MulAut.conj (f : E') • ((Subgroup.zpowers (cN j)).topologicalClosure.map ((N ⊓ π.ker).map q).subtype))

def LevelOpenNormalSubgroup : Prop :=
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
  ∀ (nN : ℕ) (cN : Fin nN → ((N ⊓ π.ker).map q)) (ix : Fin nN → Fin n) (w : Fin nN → π.ker),
    1 ≤ nN → IsCuspLabellingChoice π c N q ((N ⊓ π.ker).map q) nN cN ix w →
  (∀ (e : E') (i : Fin nN), ∃ (j : Fin nN) (f : ((N ⊓ π.ker).map q)),
      MulAut.conj e • ((Subgroup.zpowers (cN i)).topologicalClosure.map ((N ⊓ π.ker).map q).subtype) =
        MulAut.conj (f : E') • ((Subgroup.zpowers (cN j)).topologicalClosure.map ((N ⊓ π.ker).map q).subtype)) →
  ∃ (Ga0 : Subgroup E') (S₀' : Set (ValuationSubring K)), S₀ ⊆ S₀' ∧ IsOpen (Ga0 : Set E') ∧ Ga0.Normal ∧ Ga0 ⊓ π'.ker = ((N ⊓ π.ker).map q) ∧ IsOpen ((Ga0.map π' : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
    (∀ e ∈ Ga0, ∀ (j : Fin nN), ∃ f : ((N ⊓ π.ker).map q),
      MulAut.conj e • ((Subgroup.zpowers (cN j)).topologicalClosure.map ((N ⊓ π.ker).map q).subtype) =
        MulAut.conj (f : E') • ((Subgroup.zpowers (cN j)).topologicalClosure.map ((N ⊓ π.ker).map q).subtype)) ∧
    S₀'.Finite ∧ InertiaInnerOutside π' S₀' ∧ InertiaInnerOutside (π'.comp Ga0.subtype) S₀'

def LevelDenseFrobeniusPlaces : Prop :=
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
  ∀ (nN : ℕ) (cN : Fin nN → ((N ⊓ π.ker).map q)) (ix : Fin nN → Fin n) (w : Fin nN → π.ker),
    1 ≤ nN → IsCuspLabellingChoice π c N q ((N ⊓ π.ker).map q) nN cN ix w →
  ∀ (gN : ℕ), ((2 * gN : ℤ) - 2 + nN = ((N ⊓ π.ker).subgroupOf π.ker).index * ((2 * g : ℤ) - 2 + n)) →
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧
      TowerLiftExistence.LocalDatumPermutingCusps (kF (K := K) p) ((N ⊓ π.ker).map q) π'.ker nN gN l (p ^ d) cN (fun e => HE.Fr p (π' e) u d)) →
  ∀ (Ga0 : Subgroup E') (S₀' : Set (ValuationSubring K)), S₀ ⊆ S₀' → IsOpen (Ga0 : Set E') ∧ Ga0.Normal ∧ Ga0 ⊓ π'.ker = ((N ⊓ π.ker).map q) ∧ IsOpen ((Ga0.map π' : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
    (∀ e ∈ Ga0, ∀ (j : Fin nN), ∃ f : ((N ⊓ π.ker).map q),
      MulAut.conj e • ((Subgroup.zpowers (cN j)).topologicalClosure.map ((N ⊓ π.ker).map q).subtype) =
        MulAut.conj (f : E') • ((Subgroup.zpowers (cN j)).topologicalClosure.map ((N ⊓ π.ker).map q).subtype)) ∧
    S₀'.Finite ∧ InertiaInnerOutside π' S₀' ∧ InertiaInnerOutside (π'.comp Ga0.subtype) S₀' →
  ∃ PL' : Set (ValuationSubring (HE.Cl K)), PL' ⊆ PL ∧ (∀ u ∈ PL', HE.below u ∉ S₀') ∧ IsDensePlaceSet p PL' ∧
    (∀ u ∈ PL', ∃ d : ℕ, HE.DegIs p u d ∧
      TowerLiftExistence.LocalDatumPermutingCusps (kF (K := K) p) ((N ⊓ π.ker).map q) π'.ker nN gN l (p ^ d) cN (fun e => HE.Fr p (π' e) u d)) ∧ (∀ c' : Fin nN → (π'.comp Ga0.subtype).ker, (∀ i, (((c' i : Ga0) : E')) = ((cN i : ((N ⊓ π.ker).map q)) : E')) →
      SolutionOverOpenNormalSubgroup.FrH p l nN gN (Ga0.map π') (π'.comp Ga0.subtype) c' PL')

def LevelSolutionOverOpenSubgroup : Prop :=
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
  ∀ (nN : ℕ) (cN : Fin nN → ((N ⊓ π.ker).map q)) (ix : Fin nN → Fin n) (w : Fin nN → π.ker),
    1 ≤ nN → IsCuspLabellingChoice π c N q ((N ⊓ π.ker).map q) nN cN ix w →
  ∀ (gN : ℕ), ((2 * gN : ℤ) - 2 + nN = ((N ⊓ π.ker).subgroupOf π.ker).index * ((2 * g : ℤ) - 2 + n)) →
  ∀ (Ga0 : Subgroup E') (S₀' : Set (ValuationSubring K)), S₀ ⊆ S₀' → IsOpen (Ga0 : Set E') ∧ Ga0.Normal ∧ Ga0 ⊓ π'.ker = ((N ⊓ π.ker).map q) ∧ IsOpen ((Ga0.map π' : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
    (∀ e ∈ Ga0, ∀ (j : Fin nN), ∃ f : ((N ⊓ π.ker).map q),
      MulAut.conj e • ((Subgroup.zpowers (cN j)).topologicalClosure.map ((N ⊓ π.ker).map q).subtype) =
        MulAut.conj (f : E') • ((Subgroup.zpowers (cN j)).topologicalClosure.map ((N ⊓ π.ker).map q).subtype)) ∧
    S₀'.Finite ∧ InertiaInnerOutside π' S₀' ∧ InertiaInnerOutside (π'.comp Ga0.subtype) S₀' →
  ∀ PL' : Set (ValuationSubring (HE.Cl K)), PL' ⊆ PL → (∀ u ∈ PL', HE.below u ∉ S₀') → IsDensePlaceSet p PL' →
    (∀ u ∈ PL', ∃ d : ℕ, HE.DegIs p u d ∧
      TowerLiftExistence.LocalDatumPermutingCusps (kF (K := K) p) ((N ⊓ π.ker).map q) π'.ker nN gN l (p ^ d) cN (fun e => HE.Fr p (π' e) u d)) → (∀ c' : Fin nN → (π'.comp Ga0.subtype).ker, (∀ i, (((c' i : Ga0) : E')) = ((cN i : ((N ⊓ π.ker).map q)) : E')) →
      SolutionOverOpenNormalSubgroup.FrH p l nN gN (Ga0.map π') (π'.comp Ga0.subtype) c' PL') →
  ∃ (LY AY : Type) (_ : Field LY) (_ : Field AY) (_ : Algebra (HE.Cl K) LY) (_ : Algebra LY AY)
    (SY : Fin nN → HPlace (HE.Cl K) LY), IsHyperbolicCurveData (HE.Cl K) LY AY gN SY ∧
  ∃ (alY : towerGaloisGroup₂ (HE.Cl K) LY AY l (Set.range SY) ≃ₜ* ((N ⊓ π.ker).map q)), IsInertiaMarking ((N ⊓ π.ker).map q) cN l SY alY ∧
  ∃ (mAY : Ga0.map π' → LY ≃+* LY),
  (∀ g₁ g₂ x, mAY (g₁ * g₂) x = mAY g₁ (mAY g₂ x)) ∧
  (∀ g₁ (x : HE.Cl K), mAY g₁ (algebraMap _ LY x) = algebraMap _ LY ((g₁ : HE.GK K) x)) ∧
  (∀ x : LY, IsOpen {g₁ : Ga0.map π' | mAY g₁ x = x}) ∧
  (∀ g₁ i, (SY i).1.comap (mAY g₁).symm.toRingHom = (SY i).1) ∧
  ∀ (g₁ : Ga0.map π') (gh : twT (HE.Cl K) LY AY l (Set.range SY) ≃+* twT (HE.Cl K) LY AY l (Set.range SY)),
    (∀ x : LY, gh (algebraMap LY _ x) = algebraMap LY _ (mAY g₁ x)) →
    ∃ e ∈ Ga0, π' e = g₁ ∧ MarkingIntertwinesConj ((N ⊓ π.ker).map q) l SY gh alY e

end ProSigmaTower
end G
end PadicSections
