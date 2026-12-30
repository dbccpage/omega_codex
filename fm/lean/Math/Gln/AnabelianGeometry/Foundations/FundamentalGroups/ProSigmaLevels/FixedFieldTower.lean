import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.IntermediateConstants

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace ProSigmaTower

open B HR

def sigmaDeckFixedField {k L A : Type} [Field k] [Field L] [Field A] [Algebra k L] [Algebra L A] {Si : Set ℕ}
    {S0 : Set (HPlace k L)} (H : Subgroup (sigmaGaloisGroup k L A Si S0)) : IntermediateField L A :=
  (IntermediateField.fixedField H).map (sgT k L A Si S0).val

def sigmaDeckPreimage {k L A : Type} [Field k] [Field L] [Field A] [Algebra k L] [Algebra L A] {Si : Set ℕ}
    {S0 : Set (HPlace k L)} {E : Type} [Group E] [TopologicalSpace E] {F : Subgroup E}
    (al : sigmaGaloisGroup k L A Si S0 ≃ₜ* F) (N : Subgroup E) : Subgroup (sigmaGaloisGroup k L A Si S0) :=
  (N.subgroupOf F).comap al.toMulEquiv.toMonoidHom

def FixedFieldOpenNormalGalois : Prop :=
  ∀ (p l n g : ℕ) (Si : Set ℕ), p.Prime → l.Prime → p ≠ l → p ∉ Si → 1 ≤ n →
  ∀ (k L A : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field L] [Field A] [Algebra k L] [Algebra L A]
    (S : Fin n → HPlace k L), IsHyperbolicCurveData k L A g S →
  ∀ H : Subgroup (sigmaGaloisGroup k L A Si (Set.range S)), IsOpen (H : Set (sigmaGaloisGroup k L A Si (Set.range S))) → H.Normal →
    FiniteDimensional L (sigmaDeckFixedField H) ∧ IsGalois L (sigmaDeckFixedField H) ∧ Module.finrank L (sigmaDeckFixedField H) = H.index ∧
    IsSigmaNumber Si (Module.finrank L (sigmaDeckFixedField H)) ∧ twUnramOff k L A (Set.range S) (sigmaDeckFixedField H)

def DeckPreimageOpenNormal : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Field A] [Algebra k L] [Algebra L A] (Si : Set ℕ) (S0 : Set (HPlace k L))
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) (al : sigmaGaloisGroup k L A Si S0 ≃ₜ* F)
    (N : Subgroup E) [N.Normal], IsOpen (N : Set E) → F.Normal →
    IsOpen (sigmaDeckPreimage al (N ⊓ F) : Set (sigmaGaloisGroup k L A Si S0)) ∧ (sigmaDeckPreimage al (N ⊓ F)).Normal ∧
      (sigmaDeckPreimage al (N ⊓ F)).index = ((N ⊓ F).subgroupOf F).index

def IsInducedByRestriction {k L A : Type} [Field k] [Field L] [Field A] [Algebra k L] [Algebra L A] {Si : Set ℕ} {n : ℕ}
    {S : Fin n → HPlace k L} {E E' : Type} [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E']
    {F : Subgroup E} (al : sigmaGaloisGroup k L A Si (Set.range S) ≃ₜ* F) (N' : Subgroup E) (q : E →* E') (l : ℕ)
    (LY : IntermediateField L A) [Algebra k LY] {nN : ℕ} (SY : Fin nN → HPlace k LY)
    (alY : towerGaloisGroup₂ k LY A l (Set.range SY) ≃ₜ* N'.map q) : Prop :=
  (∀ x : twT k LY A l (Set.range SY), (x : A) ∈ sgT k L A Si (Set.range S)) ∧
  (∀ σ : sigmaGaloisGroup k L A Si (Set.range S), ((al σ : F) : E) ∈ N' → ∃ τ : towerGaloisGroup₂ k LY A l (Set.range SY),
    ∀ (x : twT k LY A l (Set.range SY)) (y : sgT k L A Si (Set.range S)), (y : A) = (x : A) → ((τ x : twT k LY A l (Set.range SY)) : A) = ((σ y : sgT k L A Si (Set.range S)) : A)) ∧
  ∀ (σ : sigmaGaloisGroup k L A Si (Set.range S)) (τ : towerGaloisGroup₂ k LY A l (Set.range SY)), ((al σ : F) : E) ∈ N' →
    (∀ (x : twT k LY A l (Set.range SY)) (y : sgT k L A Si (Set.range S)), (y : A) = (x : A) → ((τ x : twT k LY A l (Set.range SY)) : A) = ((σ y : sgT k L A Si (Set.range S)) : A)) →
    ((alY τ : N'.map q) : E') = q (al σ)

def CoverPlaceLabels : Prop :=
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
  letI := intermediateFieldConstAlgebra k L A (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))
  ∃ SY : Fin nN → HPlace k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))), (∀ j, (SY j).1.comap (algebraMap L (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))) = (S (ix j)).1) ∧
    (∀ (i : Fin n) (W : ValuationSubring (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))), W.comap (algebraMap L (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))) = (S i).1 → ∃! j, ix j = i ∧ (SY j).1 = W) ∧
    ∀ j, ∃ W : sigmaTowerPlace k L A Si (Set.range S), (∀ y : (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))), ∀ z : sgT k L A Si (Set.range S), (z : A) = (y : A) → (z ∈ W.1 ↔ y ∈ (SY j).1)) ∧
      ((sigmaPlaceStabilizer W).map al.toMulEquiv.toMonoidHom).map π.ker.subtype =
        MulAut.conj ((w j : π.ker) : E) • (Subgroup.zpowers (c (ix j))).topologicalClosure.map π.ker.subtype

def CoverTowerIsoByRestriction : Prop :=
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
  letI := intermediateFieldConstAlgebra k L A (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))
  ∀ SY : Fin nN → HPlace k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))), (∀ j, (SY j).1.comap (algebraMap L (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))) = (S (ix j)).1) →
    (∀ (i : Fin n) (W : ValuationSubring (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))), W.comap (algebraMap L (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))) = (S i).1 → ∃! j, ix j = i ∧ (SY j).1 = W) →
  ∃ alY : towerGaloisGroup₂ k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) A l (Set.range SY) ≃ₜ* ((N ⊓ π.ker).map q), IsInducedByRestriction al (N ⊓ π.ker) q l (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) SY alY

def CoverMarkingOfRestriction : Prop :=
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
  letI := intermediateFieldConstAlgebra k L A (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))
  ∀ SY : Fin nN → HPlace k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))), (∀ j, (SY j).1.comap (algebraMap L (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))) = (S (ix j)).1) →
    (∀ (i : Fin n) (W : ValuationSubring (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))), W.comap (algebraMap L (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))) = (S i).1 → ∃! j, ix j = i ∧ (SY j).1 = W) →
  (∀ j, ∃ W : sigmaTowerPlace k L A Si (Set.range S), (∀ y : (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))), ∀ z : sgT k L A Si (Set.range S), (z : A) = (y : A) → (z ∈ W.1 ↔ y ∈ (SY j).1)) ∧
      ((sigmaPlaceStabilizer W).map al.toMulEquiv.toMonoidHom).map π.ker.subtype =
        MulAut.conj ((w j : π.ker) : E) • (Subgroup.zpowers (c (ix j))).topologicalClosure.map π.ker.subtype) →
  ∀ alY : towerGaloisGroup₂ k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) A l (Set.range SY) ≃ₜ* ((N ⊓ π.ker).map q), IsInducedByRestriction al (N ⊓ π.ker) q l (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) SY alY →
    IsInertiaMarking ((N ⊓ π.ker).map q) cN l SY alY

def CoverFrobeniusOfRestriction : Prop :=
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
  letI := intermediateFieldConstAlgebra k L A (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))
  ∀ SY : Fin nN → HPlace k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))), (∀ j, (SY j).1.comap (algebraMap L (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))) = (S (ix j)).1) →
    (∀ (i : Fin n) (W : ValuationSubring (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))), W.comap (algebraMap L (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker)))) = (S i).1 → ∃! j, ix j = i ∧ (SY j).1 = W) →
  ∀ alY : towerGaloisGroup₂ k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) A l (Set.range SY) ≃ₜ* ((N ⊓ π.ker).map q), IsInducedByRestriction al (N ⊓ π.ker) q l (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) SY alY →
    (∀ x ∈ π'.ker, ∃ ps : twT k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) A l (Set.range SY) ≃+* twT k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) A l (Set.range SY),
      (∀ a : k, ps (algebraMap (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) _ (algebraMap k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) a)) = algebraMap (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) _ (algebraMap k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) a)) ∧
      (∀ y : (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))), ∃ z : (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))), ps (algebraMap (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) _ y) = algebraMap (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) _ z) ∧
      (∀ y : (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))), ∃ z : (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))), ps.symm (algebraMap (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) _ y) = algebraMap (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) _ z) ∧
      (∀ W : ValuationSubring (twT k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) A l (Set.range SY)),
        twOverSet k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) (Set.range SY) _ W ↔ twOverSet k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) (Set.range SY) _ (W.comap ps.toRingHom)) ∧
      MarkingIntertwinesConj ((N ⊓ π.ker).map q) l SY ps alY x) ∧
    (∀ (Q : ℕ) (P : E' → Prop),
      (∃ ph : sgT k L A Si (Set.range S) ≃+* sgT k L A Si (Set.range S), isSigmaFrobenius Q ph ∧ ∃ e : E, P (q e) ∧ SigmaMarkingIntertwines π.ker Si S ph al e) →
      ∃ ph' : twT k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) A l (Set.range SY) ≃+* twT k (sigmaDeckFixedField (sigmaDeckPreimage al (N ⊓ π.ker))) A l (Set.range SY), twFrob Q ph' ∧ ∃ e' : E', P e' ∧ MarkingIntertwinesConj ((N ⊓ π.ker).map q) l SY ph' alY e')

end ProSigmaTower
end G
end PadicSections
