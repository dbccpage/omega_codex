import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroReduction

noncomputable section

namespace PadicSections
namespace G

open B FrattiniFrame
open Pointwise

namespace HR

section FamGs

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

def IsCurveFamily (C : CurveFamilyAnyGenus p l n K π) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
    (ze : ℕ → ValuationSubring (HE.Cl K) → kF (K := K) p) : Prop :=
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
        ((C.al s' τ' : π.ker) : E) = e * (C.al s τ : E) * e⁻¹) ∧
  (∀ m b (g : HE.GK K), g ∈ Gla m b ↔ (∀ z : HE.Cl K, z ^ (l ^ b) = 1 → g z = z) ∧
    ∃ e : E, π e = g ∧ ∃ f ∈ π.ker, ∀ x ∈ π.ker, (e * x * e⁻¹)⁻¹ * (f * x * f⁻¹) ∈ frattiniSeries l π.ker m) ∧
  ∀ (h0 : 0 < n) b s, 1 ≤ b → s ∈ PL → IsPrimitiveRoot (ze b s) (l ^ b) ∧
    (∀ g : HE.GK K, ze b (HE.act g s) = ze b s) ∧
    ∃ W : towerPlace (kF (K := K) p) (C.L s) (C.A s) l (Set.range (C.S s)),
      twOverSet _ (C.L s) {C.S s ⟨0, h0⟩} _ W.1 ∧ FrattiniFrame.IsCanonicalGeneratorAtLevel l b (ze b s) W ((C.al s).symm (c ⟨0, h0⟩))

end FamGs

end HR

end G
end PadicSections
