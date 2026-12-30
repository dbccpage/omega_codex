import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.FiniteSupportCoefficients
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.OpenNormalSubgroup

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace TowerLiftExistence

open B HR

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def LocalDatumPermutingCusps (k : Type) [Field k] (F P0 : Subgroup E) (n g l Q : ℕ) (c : Fin n → F) (P : E → Prop) : Prop :=
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra k L) (_ : Algebra L A)
    (S : Fin n → HPlace k L), IsHyperbolicCurveData k L A g S ∧
  ∃ al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F, IsInertiaMarking F c l S al ∧
  (∀ x ∈ P0, ∃ ps : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S),
    (∀ a : k, ps (algebraMap L _ (algebraMap k L a)) = algebraMap L _ (algebraMap k L a)) ∧
    (∀ y : L, ∃ z : L, ps (algebraMap L _ y) = algebraMap L _ z) ∧
    (∀ y : L, ∃ z : L, ps.symm (algebraMap L _ y) = algebraMap L _ z) ∧
    (∀ W : ValuationSubring (twT k L A l (Set.range S)),
      twOverSet k L (Set.range S) _ W ↔ twOverSet k L (Set.range S) _ (W.comap ps.toRingHom)) ∧
    MarkingIntertwinesConj F l S ps al x) ∧
  ∃ ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S),
    twFrob Q ph ∧ ∃ e : E, P e ∧ MarkingIntertwinesConj F l S ph al e

variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]

def IsCompatibleTowerAutomorphism {n : ℕ} (l : ℕ) (π : E →* HE.GK K) (F : Subgroup E) (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (e : E)
    (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)) : Prop :=
  (∀ x : L, ∃ y : L, th (algebraMap L _ x) = algebraMap L _ y) ∧
  (∀ x : L, ∃ y : L, th.symm (algebraMap L _ x) = algebraMap L _ y) ∧
  (∀ x : HE.Cl K, th (algebraMap L _ (algebraMap _ L x)) = algebraMap L _ (algebraMap _ L ((π e) x))) ∧
  MarkingIntertwinesConj F l S th al e

def CuspPermutationHypotheses (p l n g : ℕ) (π : E →* HE.GK K) (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L) : Prop :=
  F.Normal ∧ F ≤ π.ker ∧ IsClosed (F : Set E) ∧ (F.subgroupOf π.ker).FiniteIndex ∧
  IsOpen (Ga0 : Set E) ∧ Ga0.Normal ∧ Ga0 ⊓ π.ker = F ∧
  S₀.Finite ∧ InertiaInnerOutside π S₀ ∧ (∀ u ∈ PL, HE.below u ∉ S₀) ∧ IsDensePlaceSet p PL ∧
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧
    LocalDatumPermutingCusps (kF (K := K) p) F π.ker n g l (p ^ d) c (fun e => HE.Fr p (π e) u d)) ∧
  InertiaInnerOutside (π.comp Ga0.subtype) S₀ ∧
  (∀ c' : Fin n → (π.comp Ga0.subtype).ker, (∀ i, (((c' i : Ga0) : E)) = ((c i : F) : E)) →
    SolutionOverOpenNormalSubgroup.FrH p l n g (Ga0.map π) (π.comp Ga0.subtype) c' PL) ∧
  (∀ (e : E) (i : Fin n), ∃ (j : Fin n) (f : F),
    MulAut.conj e • ((Subgroup.zpowers (c i)).topologicalClosure.map F.subtype) =
      MulAut.conj (f : E) • ((Subgroup.zpowers (c j)).topologicalClosure.map F.subtype)) ∧
  IsHyperbolicCurveData (HE.Cl K) L A g S ∧ IsInertiaMarking F c l S al ∧
  (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
  (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L ((g₁ : HE.GK K) x)) ∧
  (∀ x : L, IsOpen {g₁ : Ga0.map π | mA g₁ x = x}) ∧
  (∀ g₁ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1) ∧
  ∀ (g₁ : Ga0.map π) (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
    (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
    ∃ e ∈ Ga0, π e = g₁ ∧ MarkingIntertwinesConj F l S gh al e


def ExistsUniqueTowerAutomorphism : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
    ∀ e, ∃ th, IsCompatibleTowerAutomorphism (L := L) (A := A) l π F S al e th ∧ ∀ th', IsCompatibleTowerAutomorphism l π F S al e th' → th' = th

def CuspPermutationUniqueness : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
    ∀ e th th', IsCompatibleTowerAutomorphism (L := L) (A := A) l π F S al e th → IsCompatibleTowerAutomorphism l π F S al e th' → th' = th

def CuspPermutationExistsNoModel : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
    ¬ CurveSolutionUniqueness.HasModel p L S → ∀ e, ∃ th, IsCompatibleTowerAutomorphism (L := L) (A := A) l π F S al e th

def CuspPermutationExistsWithModel : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (F Ga0 : Subgroup E) (c : Fin n → F) (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K)))
    (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (mA : Ga0.map π → L ≃+* L),
    CuspPermutationHypotheses p l n g π F Ga0 c S₀ PL S al mA →
    CurveSolutionUniqueness.HasModel p L S → ∀ e, ∃ th, IsCompatibleTowerAutomorphism (L := L) (A := A) l π F S al e th

theorem existsUniqueTowerAutomorphism_of_cuspPermutation (hU : CuspPermutationUniqueness) (hN : CuspPermutationExistsNoModel) (hM : CuspPermutationExistsWithModel) : ExistsUniqueTowerAutomorphism := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π hπ hπs F Ga0 c S₀ PL L A _ _ _ _ S al mA hI e
  have hex : ∃ th, IsCompatibleTowerAutomorphism (L := L) (A := A) l π F S al e th := by
    by_cases hm : CurveSolutionUniqueness.HasModel p L S
    · exact hM p l n g hp hl hpl hn ka K hK E π hπ hπs F Ga0 c S₀ PL L A S al mA hI hm e
    · exact hN p l n g hp hl hpl hn ka K hK E π hπ hπs F Ga0 c S₀ PL L A S al mA hI hm e
  obtain ⟨th, hth⟩ := hex
  exact ⟨th, hth, fun th' h' => hU p l n g hp hl hpl hn ka K hK E π hπ hπs F Ga0 c S₀ PL L A S al mA hI e th th' hth h'⟩

end TowerLiftExistence
end G
end PadicSections
