import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TuplesAndPoints
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.LayerAtCusp

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneDeterminantLaw

open HR B GenusOneLevelSubgroup


def QuotientSolutionFrobeniusTwist : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) (i j : Fin n) (b : ℕ) (GM : Subgroup (HE.GK K))
    (z : (Fin 2 → ZMod (l ^ b)) → Option (HE.Cl K)) (ze : ℕ → kF (K := K) p),
    p.Prime → CharP K p → IsTwoCuspQuotientSolution p l π c S₀ la i j b GM z ze →
  ∀ (e : ℕ) (fr : HE.Cl K ≃+* HE.Cl K) (fr' : kF (K := K) p ≃+* kF (K := K) p),
    (∀ x, fr x = x ^ (p ^ e)) → (∀ x, fr' x = x ^ (p ^ e)) →
    IsTwoCuspQuotientSolution p l π c S₀ la i j b GM (fun ta => (z ta).map fr) (fun j' => fr' (ze j')) ∧
    IsTwoCuspQuotientSolution p l π c S₀ la i j b GM (fun ta => (z ta).map fr.symm) (fun j' => fr'.symm (ze j'))

def QuotientSolutionConstantTwist : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) (i j : Fin n) (b : ℕ) (GM : Subgroup (HE.GK K))
    (z0 : (Fin 2 → ZMod (l ^ b)) → Option (kF (K := K) p)) (ze : ℕ → kF (K := K) p),
    p.Prime → CharP K p →
    IsTwoCuspQuotientSolution p l π c S₀ la i j b GM (fun ta => (z0 ta).map (fun y => (y : HE.Cl K))) ze →
  ∀ ta0 : kF (K := K) p ≃+* kF (K := K) p,
    IsTwoCuspQuotientSolution p l π c S₀ la i j b GM (fun ta => (z0 ta).map (fun y => ((ta0 y : kF (K := K) p) : HE.Cl K)))
      (fun j' => ta0 (ze j'))

def TriIso {k k' Y Y' : Type} [Field k] [Field k'] [Field Y] [Field Y'] [Algebra k Y] [Algebra k' Y']
    {A : Type} [AddCommGroup A] (T : Tri k Y A) (T' : Tri k' Y' A) (si : k ≃+* k') (th : Y ≃+* Y') : Prop :=
  (∀ c : k, th (algebraMap k Y c) = algebraMap k' Y' (si c)) ∧ th T.y = T'.y ∧
  (∀ x, x ∈ T'.O.1 ↔ th.symm x ∈ T.O.1) ∧ (∀ x, x ∈ T'.Q.1 ↔ th.symm x ∈ T.Q.1) ∧
  ∀ (a : Multiplicative A) (x : Y), th (T.tr a x) = T'.tr a (th x)

def TripleUniqueness : Prop :=
  ∀ (l : ℕ) (k k' Y Y' : Type) [Field k] [Field k'] [Field Y] [Field Y'] [Algebra k Y] [Algebra k' Y']
    (A : Type) [AddCommGroup A] (t₀ t₁ t₂ : A) (T : Tri k Y A) (T' : Tri k' Y' A),
    IsFreeGenusOneAction l t₀ t₁ t₂ T → IsFreeGenusOneAction l t₀ t₁ t₂ T' →
  ∀ (si : k ≃+* k') (th : Y ≃+* Y'),
    (∀ c : k, th (algebraMap k Y c) = algebraMap k' Y' (si c)) →
    (∀ x, x ∈ T'.O.1 ↔ th.symm x ∈ T.O.1) → (∀ x, x ∈ T'.Q.1 ↔ th.symm x ∈ T.Q.1) →
    (∀ (a : Multiplicative A) (x : Y), th (T.tr a x) = T'.tr a (th x)) →
    th T.y = T'.y ∧ ∀ a, T'.z a = (T.z a).map si

def AuxiliaryStatementTwentySeven : Prop :=
  ∀ (p l : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (k k' L L' A A' : Type) [Field k] [Field k'] [Field L] [Field L'] [Field A] [Field A'] [CharP k p] [CharP k' p]
    [Algebra k L] [Algebra k' L'] [Algebra L A] [Algebra L' A'] {n n' : ℕ}
    (S : Fin n → HPlace k L) (S' : Fin n' → HPlace k' L') (i : Fin n) (i' : Fin n') {b0 b : ℕ} (h : b0 ≤ b)
    (lam : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ b)))
    (lam' : towerGaloisGroup₂ k' L' A' l (Set.range S') →* Multiplicative (Fin 2 → ZMod (l ^ b)))
    (lamN : towerGaloisGroup₂ k L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ b0)))
    (lamN' : towerGaloisGroup₂ k' L' A' l (Set.range S') →* Multiplicative (Fin 2 → ZMod (l ^ b0))),
    (∀ s, LA.redL (pow_dvd_pow l h) (lam s) = lamN s) → (∀ s, LA.redL (pow_dvd_pow l h) (lam' s) = lamN' s) →
  ∀ (W Ws : towerPlace k L A l (Set.range S)) (W' Obj38 : towerPlace k' L' A' l (Set.range S'))
    (TM : Tri k (kernelFixedField₂ lam) (Fin 2 → ZMod (l ^ b))) (TN : Tri k (kernelFixedField₂ lamN) (Fin 2 → ZMod (l ^ b0)))
    (TM' : Tri k' (kernelFixedField₂ lam') (Fin 2 → ZMod (l ^ b))) (TN' : Tri k' (kernelFixedField₂ lamN') (Fin 2 → ZMod (l ^ b0))),
    IsTwoCuspLayerTriple S i i lam W Ws TM → IsTwoCuspLayerTriple S i i lamN W Ws TN →
    IsTwoCuspLayerTriple S' i' i' lam' W' Obj38 TM' → IsTwoCuspLayerTriple S' i' i' lamN' W' Obj38 TN' →
  ∀ si : k ≃+* k', (∀ a, TM'.z a = (TM.z a).map si) →
    (∀ a, TN'.z a = (TN.z a).map si) ∧
    ∀ thM : kernelFixedField₂ lam ≃+* kernelFixedField₂ lam', TriIso TM TM' si thM →
      ∃ thetaNNReal : kernelFixedField₂ lamN ≃+* kernelFixedField₂ lamN', TriIso TN TN' si thetaNNReal ∧
        ∀ (x : kernelFixedField₂ lamN) (x₂ : kernelFixedField₂ lam),
          (x : twT k L A l (Set.range S)) = x₂ → ((thetaNNReal x : _) : twT k' L' A' l (Set.range S')) = ((thM x₂ : _) : _)

def DatumPlacesExist (n : ℕ) : Prop :=
  LabelledGenusOneHypotheses n fun p l _ K _ E _ _ _ π c S₀ la => ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀,
  ∀ (d : ℕ) (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin n → HPlace (kF (K := K) p) L) (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)) (e : E),
    GenusOneDatumAtPlace p l π c u d S al ph e →
  ∃ Wj : Fin n → towerPlace (kF (K := K) p) L A l (Set.range S),
    (∀ j, twOverSet (kF (K := K) p) L {S j} _ (Wj j).1 ∧
      (twStab (Wj j)).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c j)).topologicalClosure) ∧
    (∀ b : ℕ, baseN l ≤ l ^ b → ∀ i j : Fin n,
      ∃ Tr : Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la b).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b)),
        IsTwoCuspLayerTriple S i j ((laM l la b).comp al.toMulEquiv.toMonoidHom) (Wj i) (Wj j) Tr) ∧
    ∀ i, ∃ zeu : ℕ → kF (K := K) p, HasTameValue (Wj i) (al.symm (c i)) zeu

end GenusOneDeterminantLaw
end G
end PadicSections
