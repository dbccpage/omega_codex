import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.CofinitePlaces

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace GenusOneLevelSubgroup

open HR B

def GenusOneDatumAtPlace {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {n : ℕ} (p l : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (u : ValuationSubring (HE.Cl K)) (d : ℕ)
    {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin n → HPlace (kF (K := K) p) L)
    (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)) (e : E) :
    Prop :=
  HE.DegIs p u d ∧ IsHyperbolicCurveData (kF (K := K) p) L A 1 S ∧ IsInertiaMarking π.ker c l S al ∧ twFrob (p ^ d) ph ∧
    KeepsS l S ph ∧ HE.Fr p (π e) u d ∧ MarkingIntertwinesConj π.ker l S ph al e

def LabelledGenusOneHypotheses (n : ℕ) (C : ∀ (p l : ℕ) [Fact l.Prime] (K : Type) [Field K] (E : Type) [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K), (Fin n → π.ker) →
    Set (ValuationSubring K) → (π.ker →* Multiplicative (Fin 2 → ℤ_[l])) → Prop) : Prop :=
  ∀ (p l : ℕ), p.Prime → ∀ [Fact l.Prime], p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → InertiaInnerOutside π S₀ →
  (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, ∃ d : ℕ, ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (kF (K := K) p) L)
      (_ : Algebra L A) (S : Fin n → HPlace (kF (K := K) p) L)
      (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker)
      (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)) (e : E),
      GenusOneDatumAtPlace p l π c u d S al ph e) →
  ∀ la : π.ker →* Multiplicative (Fin 2 → ℤ_[l]), IsAdicLabelling l c la → C p l K E π c S₀ la

def baseN (l : ℕ) : ℕ := if l = 2 then 4 else l

def GenusOneQuotientDatum (p l : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) {n : ℕ} (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (la : π.ker →* Multiplicative (Fin 2 → ℤ_[l])) (b : ℕ) (h0 : 0 < n) (GM : Subgroup (HE.GK K))
    (z : (Fin 2 → ZMod (l ^ b)) → Option (HE.Cl K)) (ze : ℕ → kF (K := K) p) : Prop :=
  GM.Normal ∧ IsOpen (GM : Set (HE.GK K)) ∧
  (∀ g ∈ GM, ∃ e : E, π e = g ∧
    (∀ f : π.ker, laM l la b ⟨e * f.1 * e⁻¹, (MonoidHom.normal_ker π).conj_mem f.1 f.2 e⟩ = laM l la b f) ∧
    ∀ i, ∃ x ∈ LevelSubgroup₆ c (l ^ b),
      (MulAut.conj e • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype)) =
        MulAut.conj (x : E) • ((Subgroup.zpowers (c i)).topologicalClosure.map π.ker.subtype)) ∧
  twRoots (kF (K := K) p) l ze ∧
  (∀ g ∈ GM, ∀ ta, Option.map (⇑g) (z ta) = z ta) ∧
  (∃ T : Set (ValuationSubring K), T.Finite ∧ ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, HE.below u ∉ T →
    ∃ zu : (Fin 2 → ZMod (l ^ b)) → Option (kF (K := K) p),
      (∀ ta, GenusZeroPrimeToP.RedEq p u (z ta) (zu ta)) ∧ (∀ ta ta', zu ta = zu ta' → z ta = z ta')) ∧
  ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S₀, ∀ zu : (Fin 2 → ZMod (l ^ b)) → Option (kF (K := K) p),
    (∀ ta, GenusZeroPrimeToP.RedEq p u (z ta) (zu ta)) → (∀ ta ta', zu ta = zu ta' → z ta = z ta') →
  ∀ (d : ℕ) (L A : Type) [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
    (S : Fin n → HPlace (kF (K := K) p) L) (al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker)
    (ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S)) (e : E),
    GenusOneDatumAtPlace p l π c u d S al ph e →
  ∀ (W Ws : towerPlace (kF (K := K) p) L A l (Set.range S))
    (Tr : Tri (kF (K := K) p) (kernelFixedField₂ ((laM l la b).comp al.toMulEquiv.toMonoidHom)) (Fin 2 → ZMod (l ^ b))),
    IsLayerTriple S ((laM l la b).comp al.toMulEquiv.toMonoidHom) W Ws Tr →
    (twStab W).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c ⟨0, h0⟩)).topologicalClosure →
    (∀ h1 : 1 < n, (twStab Ws).map al.toMulEquiv.toMonoidHom = (Subgroup.zpowers (c ⟨1, h1⟩)).topologicalClosure) →
  ∀ zeu : ℕ → kF (K := K) p, HasTameValue W (al.symm (c ⟨0, h0⟩)) zeu →
  ∃ si : kF (K := K) p ≃+* kF (K := K) p, (∀ ta, zu ta = (Tr.z ta).map si) ∧ ∀ j, si (zeu j) = ze j

def QuotientSolutionExists (n : ℕ) : Prop :=
  LabelledGenusOneHypotheses n fun p l _ K _ E _ _ _ π c S₀ la => n ≤ 2 → ∀ b : ℕ, baseN l ≤ l ^ b → ∃ h0 : 0 < n,
  ∃ (GM : Subgroup (HE.GK K)) (z : (Fin 2 → ZMod (l ^ b)) → Option (HE.Cl K)) (ze : ℕ → kF (K := K) p),
    GenusOneQuotientDatum p l π c S₀ la b h0 GM z ze

end GenusOneLevelSubgroup
end G
end PadicSections
