import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyConditions
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroCalculus
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.InnerActionSubgroup

noncomputable section

namespace PadicSections
namespace G

open B FrattiniFrame
open Pointwise

namespace FamCut

open HR

section FamGs

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

def IsCurveFamilyWithTransports (C : CurveFamilyAnyGenus p l n K π) : Prop :=
  (∀ s ∈ PL, B.IsFunField (kF (K := K) p) (C.L s) ∧ B.IsGenus (kF (K := K) p) (C.L s) (C.g : ℤ) ∧
    Function.Injective (C.S s) ∧ twHypS (Set.range (C.S s)) ∧ IsAlgClosed (C.A s) ∧
    Algebra.IsAlgebraic (C.L s) (C.A s) ∧
    ∀ i, ∃ W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)),
      twOverSet _ (C.L s) {C.S s i} _ W.1 ∧ ∃ f : π.ker, (twStab W).map (C.al s).toMulEquiv.toMonoidHom =
        MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure) ∧
  (∀ g s s' (h : HE.act g s = s'), s ∈ PL → ∀ x y : kF (K := K) p, (y : HE.Cl K) = g x →
    C.tr g s s' h (algebraMap _ _ x) = algebraMap _ _ y) ∧
  (∀ g g' s s' s'' (h₁ : HE.act (g * g') s = s'') (h₂ : HE.act g s' = s'') (h₃ : HE.act g' s = s'), s ∈ PL →
    ∀ x, C.tr (g * g') s s'' h₁ x = C.tr g s' s'' h₂ (C.tr g' s s' h₃ x)) ∧
  (∀ g s s' (h : HE.act g s = s'), s ∈ PL → ∀ i, (C.S s' i).1 = (C.S s i).1.comap (C.tr g s s' h).symm.toRingHom) ∧
  (∀ g s (h : HE.act g s = s), s ∈ PL → ∀ x, {y | ∃ m : ℕ, (⇑(C.tr g s s h))^[m] x = y}.Finite) ∧
  (∀ g s (h : HE.act g s = s), s ∈ PL → HE.InertAt g s → ∀ x, C.tr g s s h x = x) ∧
  (∀ g s s' (h : HE.act g s = s'), s ∈ PL →
    ∀ gh : twT (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)) ≃+*
        twT (kF (K := K) p) (C.L s') (C.A s') l (Set.range (C.S s')),
      (∀ x : C.L s, gh (algebraMap _ _ x) = algebraMap _ _ (C.tr g s s' h x)) →
      ∃ e : E, π e = g ∧ ∀ τ τ', (∀ x, τ' (gh x) = gh (τ x)) →
        ((C.al s' τ' : π.ker) : E) = e * (C.al s τ : E) * e⁻¹)

def IsInvariantPrimitiveRootSystem (C : CurveFamilyAnyGenus p l n K π) (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) : Prop :=
  ∀ (h0 : 0 < n) b s, 1 ≤ b → s ∈ PL → IsPrimitiveRoot (ze b s) (l ^ b) ∧
    (∀ g : HE.GK K, ze b (HE.act g s) = ze b s) ∧
    ∃ W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)),
      twOverSet _ (C.L s) {C.S s ⟨0, h0⟩} _ W.1 ∧ FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b s) W ((C.al s).symm (c ⟨0, h0⟩))

end FamGs

def CurveFamilyWithTransportsExists : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ →
    ∃ C : CurveFamilyAnyGenus p l n K π, C.g = g ∧ IsCurveFamilyWithTransports p l n π c PL C

def CurveFamilyPrimitiveRootsExist : Prop := ∀ (p l n g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l n g π c PL ka S₀ → 1 ≤ n →
    ∀ C : CurveFamilyAnyGenus p l n K π, C.g = g → IsCurveFamilyWithTransports p l n π c PL C →
    ∃ ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p, IsInvariantPrimitiveRootSystem p l n π c PL C ze

theorem allGeneraFamily_of_transports_of_primitiveRoots (hA : CurveFamilyWithTransportsExists) (hZ : CurveFamilyPrimitiveRootsExist) : CurveFamilyAllGenera := by
  intro p l n g ka K _ _ _ _ _ E _ _ _ _ _ _ π c S₀ PL hy hn
  obtain ⟨C, hg, h1, h2, h3, h4, h5, h6, h7⟩ := hA p l n g ka K E π c S₀ PL hy
  obtain ⟨ze, hze⟩ := hZ p l n g ka K E π c S₀ PL hy hn C hg ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨C, fun m b => (inner_mod_frattini_isSubgroup l K E π m b).choose, ze, hg,
    h1, h2, h3, h4, h5, h6, h7, fun m b g => (inner_mod_frattini_isSubgroup l K E π m b).choose_spec g, hze⟩

end FamCut
end G
end PadicSections
