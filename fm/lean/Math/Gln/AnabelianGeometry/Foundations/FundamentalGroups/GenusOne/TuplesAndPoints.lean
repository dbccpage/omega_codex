import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.CuspPairs

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneDeterminantLaw

open HR B GenusOneLevelSubgroup

def reduceLabel (l : ℕ) {b0 b : ℕ} (h : b0 ≤ b) (t : Fin 2 → ZMod (l ^ b)) : Fin 2 → ZMod (l ^ b0) :=
  fun k => ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ b0)) (t k)

def DatTri (p l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (h0 : 0 < n)
    (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) {L A : Type} [Field L] [Field A]
    [Algebra (kF (K := K) p) L] [Algebra L A] (S : Fin n → HPlace (kF (K := K) p) L)
    (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker) (j : Fin n) (b : ℕ)
    (W Ws : towerPlace (kF (K := K) p) L A l (Set.range S))
    (Tr : Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la b).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b))) :
    Prop :=
  IsTwoCuspLayerTriple S ⟨0, h0⟩ j ((laM l la b).comp al.toMulEquiv.toMonoidHom) W Ws Tr ∧
  (twStab W).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c ⟨0, h0⟩)).topologicalClosure ∧
  (⟨0, h0⟩ ≠ j → (twStab Ws).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c j)).topologicalClosure)

def GenusOneCurveTupleDatum (p l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) (h0 : 0 < n) (b0 : ℕ) {n' : ℕ} (h0' : 0 < n')
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n' → HPlace (HE.Cl K) L)
    (W Ws : towerPlace (HE.Cl K) L A l (Set.range S)) (GN : Subgroup (HE.GK K))
    (ze : ℕ → kF (K := K) p) (T₁ : Set (ValuationSubring K))
    (lam : ∀ j : ℕ, towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ (b0 + j))))
    (Tr : ∀ j : ℕ, Tri (HE.Cl K) (kernelFixedField₂ (lam j)) (Fin 2 → ZMod (l ^ (b0 + j)))) : Prop :=
  IsHyperbolicCurveData (HE.Cl K) L A 1 S ∧ T₁.Finite ∧
  (∀ j, IsTwoCuspLayerTriple S ⟨0, h0'⟩ ⟨0, h0'⟩ (lam j) W Ws (Tr j)) ∧
  (∀ j s, reduceLabel l (Nat.le_add_right b0 j) (Multiplicative.toAdd (lam j s)) = Multiplicative.toAdd (lam 0 s)) ∧
  IsTwoCuspQuotientSolution p l π c S₀ la ⟨0, h0⟩ ⟨0, h0⟩ b0 GN (Tr 0).z ze ∧
  (∀ j, ∃ GM : Subgroup (HE.GK K), IsTwoCuspQuotientSolution p l π c S₀ la ⟨0, h0⟩ ⟨0, h0⟩ (b0 + j) GM (Tr j).z ze) ∧
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, HE.below u ∉ T₁ →
  ∀ (d : ℕ) (L' A' : Type) [Field L'] [Field A'] [Algebra (kF (K := K) p) L'] [Algebra L' A']
    (S' : Fin n → HPlace (kF (K := K) p) L') (al : towerGaloisGroup₂ (kF (K := K) p) L' A' l (Set.range S') ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L' A' l (Set.range S') ≃+* twT (kF (K := K) p) L' A' l (Set.range S')) (e : E),
    GenusOneDatumAtPlace p l π c u d S' al ph e →
  ∀ (W' Obj38 : towerPlace (kF (K := K) p) L' A' l (Set.range S'))
    (TrN : Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la b0).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b0))),
    DatTri p l π c h0 la S' al ⟨0, h0⟩ b0 W' Obj38 TrN →
  ∀ zeu : ℕ → kF (K := K) p, HasTameValue W' (al.symm (c ⟨0, h0⟩)) zeu →
  ∀ zu : (Fin 2 → ZMod (l ^ b0)) → Option (kF (K := K) p), (∀ ta, GenusZeroPrimeToP.RedEq p u ((Tr 0).z ta) (zu ta)) →
  ∀ si : kF (K := K) p ≃+* kF (K := K) p, (∀ ta, zu ta = (TrN.z ta).map si) → (∀ j, si (zeu j) = ze j) →
  ∀ j : ℕ,
  ∀ TrM : Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la (b0 + j)).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ (b0 + j))),
    DatTri p l π c h0 la S' al ⟨0, h0⟩ (b0 + j) W' Obj38 TrM →
  ∀ zuM : (Fin 2 → ZMod (l ^ (b0 + j))) → Option (kF (K := K) p), (∀ ta, GenusZeroPrimeToP.RedEq p u ((Tr j).z ta) (zuM ta)) →
    ∀ ta, zuM ta = (TrM.z ta).map si

def Pts (p l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) (h0 : 0 < n) (b0 : ℕ)
    {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (W : towerPlace (HE.Cl K) L A l (Set.range S)) (GN : Subgroup (HE.GK K))
    (ze : ℕ → kF (K := K) p) (lamN : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ b0)))
    (zN : (Fin 2 → ZMod (l ^ b0)) → Option (HE.Cl K)) (G' : Subgroup (HE.GK K))
    (Wj : Fin n → towerPlace (HE.Cl K) L A l (Set.range S)) (w : Fin n → Tri (HE.Cl K) (kernelFixedField₂ lamN) (Fin 2 → ZMod (l ^ b0))) :
    Prop :=
  G' ≤ GN ∧ G'.Normal ∧ IsOpen (G' : Set (HE.GK K)) ∧
  (∀ g ∈ G', ∃ e : E, π e = g ∧
    (∀ f : π.ker, laM l la b0 ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩ = laM l la b0 f) ∧
    ∀ i, ∃ x ∈ LevelSubgroup₆ c (l ^ b0),
      (MulAut.conj e • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype)) =
        MulAut.conj (x : E) • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype)) ∧
  (∀ j, IsTwoCuspLayerTriple S ⟨0, h0⟩ j lamN W (Wj j) (w j)) ∧
  (∀ j, ⟨0, h0⟩ ≠ j → twOverSet (HE.Cl K) L {S j} _ (Wj j).1) ∧
  (∀ g ∈ G', ∀ j ta, Option.map (⇑g) ((w j).z ta) = (w j).z ta) ∧
  ∀ g ∈ G', ∀ N₁ : Subgroup (HE.GK K), N₁.Normal → IsOpen (N₁ : Set (HE.GK K)) →
  ∀ T : Set (ValuationSubring K), T.Finite →
  ∃ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, HE.below u ∉ T ∧ ∃ h ∈ G', g⁻¹ * h ∈ N₁ ∧ ∃ D : ℕ, HE.Fr p h u D ∧
  ∃ (d : ℕ) (L' A' : Type) (_ : Field L') (_ : Field A') (_ : Algebra (kF (K := K) p) L') (_ : Algebra L' A')
    (S' : Fin n → HPlace (kF (K := K) p) L') (al : towerGaloisGroup₂ (kF (K := K) p) L' A' l (Set.range S') ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L' A' l (Set.range S') ≃+* twT (kF (K := K) p) L' A' l (Set.range S')) (e : E),
    GenusOneDatumAtPlace p l π c u d S' al ph e ∧
  ∃ (W' : towerPlace (kF (K := K) p) L' A' l (Set.range S')) (Wj' : Fin n → towerPlace (kF (K := K) p) L' A' l (Set.range S'))
    (wu : Fin n → Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la b0).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b0)))
    (zeu : ℕ → kF (K := K) p) (si : kF (K := K) p ≃+* kF (K := K) p),
    (∀ j, DatTri p l π c h0 la S' al j b0 W' (Wj' j) (wu j)) ∧ HasTameValue W' (al.symm (c ⟨0, h0⟩)) zeu ∧
    (∀ j, si (zeu j) = ze j) ∧
    (∃ zu : (Fin 2 → ZMod (l ^ b0)) → Option (kF (K := K) p),
      (∀ ta, GenusZeroPrimeToP.RedEq p u (zN ta) (zu ta)) ∧ ∀ ta, zu ta = ((wu ⟨0, h0⟩).z ta).map si) ∧
    ∀ j, ⟨0, h0⟩ ≠ j → ∃ wj : (Fin 2 → ZMod (l ^ b0)) → Option (kF (K := K) p),
      (∀ ta, GenusZeroPrimeToP.RedEq p u ((w j).z ta) (wj ta)) ∧ ∀ ta, wj ta = ((wu j).z ta).map si

def GenusOneModelOfBaseLevel (n : ℕ) : Prop :=
  LabelledGenusOneHypotheses n fun p l _ K _ _ _ _ _ π c S₀ la => ∀ (h0 : 0 < n) (b0 : ℕ), l ^ b0 = baseN l →
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (W Ws : towerPlace (HE.Cl K) L A l (Set.range S)) (GN : Subgroup (HE.GK K))
    (ze : ℕ → kF (K := K) p) (T₁ : Set (ValuationSubring K))
    (lam : ∀ j : ℕ, towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ (b0 + j))))
    (Tr : ∀ j : ℕ, Tri (HE.Cl K) (kernelFixedField₂ (lam j)) (Fin 2 → ZMod (l ^ (b0 + j)))),
    GenusOneCurveTupleDatum p l π c S₀ la h0 b0 h0 L A S W Ws GN ze T₁ lam Tr →
  ∀ (G' : Subgroup (HE.GK K)) (Wj : Fin n → towerPlace (HE.Cl K) L A l (Set.range S))
    (w : Fin n → Tri (HE.Cl K) (kernelFixedField₂ (lam 0)) (Fin 2 → ZMod (l ^ b0))),
    Pts p l π c S₀ la h0 b0 S W GN ze (lam 0) (Tr 0).z G' Wj w →
  LA.HasGenusOneTowerModel l π c

def AuxiliaryStatementTwentySix (n : ℕ) : Prop :=
  LabelledGenusOneHypotheses n fun p l _ K _ _ _ _ _ π c S₀ la => ∀ (h0 : 0 < n) (b0 : ℕ), l ^ b0 = baseN l →
  (∀ j : ℕ, ∃ (GM : Subgroup (HE.GK K)) (z : (Fin 2 → ZMod (l ^ (b0 + j))) → Option (HE.Cl K))
    (ze : ℕ → kF (K := K) p), IsTwoCuspQuotientSolution p l π c S₀ la ⟨0, h0⟩ ⟨0, h0⟩ (b0 + j) GM z ze) →
  ∀ (GN : Subgroup (HE.GK K)) (z : (Fin 2 → ZMod (l ^ b0)) → Option (HE.Cl K)) (ze : ℕ → kF (K := K) p),
    IsTwoCuspQuotientSolution p l π c S₀ la ⟨0, h0⟩ ⟨0, h0⟩ b0 GN z ze →
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin 1 → HPlace (HE.Cl K) L) (W Ws : towerPlace (HE.Cl K) L A l (Set.range S)) (T₁ : Set (ValuationSubring K))
    (lam : ∀ j : ℕ, towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) →* Multiplicative (Fin 2 → ZMod (l ^ (b0 + j))))
    (Tr : ∀ j : ℕ, Tri (HE.Cl K) (kernelFixedField₂ (lam j)) (Fin 2 → ZMod (l ^ (b0 + j)))),
    GenusOneCurveTupleDatum p l π c S₀ la h0 b0 Nat.one_pos L A S W Ws GN ze T₁ lam Tr ∧ (Tr 0).z = z

end GenusOneDeterminantLaw
end G
end PadicSections
