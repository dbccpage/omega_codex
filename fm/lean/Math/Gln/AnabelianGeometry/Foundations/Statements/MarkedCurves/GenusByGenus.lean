import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace HR

open B

def LawGOn (P : ℕ → Prop) : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n → P g →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K), Continuous π → Function.Surjective π →
  ∀ (c : Fin n → π.ker) (S₀ : Set (ValuationSubring K)), S₀.Finite → InertiaInnerOutside π S₀ →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), (∀ u ∈ PL, HE.below u ∉ S₀) → IsDensePlaceSet p PL →
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧
    ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (kF (K := K) p) L) (_ : Algebra L A)
      (S : Fin n → HPlace (kF (K := K) p) L), IsHyperbolicCurveData (kF (K := K) p) L A g S ∧
    ∃ al : towerGaloisGroup₂ (kF (K := K) p) L A l (Set.range S) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S al ∧
    ∃ ph : twT (kF (K := K) p) L A l (Set.range S) ≃+* twT (kF (K := K) p) L A l (Set.range S),
      twFrob (p ^ d) ph ∧ KeepsS l S ph ∧ ∃ e : E, HE.Fr p (π e) u d ∧ MarkingIntertwinesConj π.ker l S ph al e) →
  ∃ (L A : Type) (_ : Field L) (_ : Field A) (_ : Algebra (HE.Cl K) L) (_ : Algebra L A)
    (S : Fin n → HPlace (HE.Cl K) L), IsHyperbolicCurveData (HE.Cl K) L A g S ∧
  ∃ al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker, IsInertiaMarking π.ker c l S al ∧
  ∃ mA : HE.GK K → L ≃+* L,
    (∀ g₁ g₂ x, mA (g₁ * g₂) x = mA g₁ (mA g₂ x)) ∧
    (∀ g₁ (x : HE.Cl K), mA g₁ (algebraMap _ L x) = algebraMap _ L (g₁ x)) ∧
    (∀ x : L, IsOpen {g₁ : HE.GK K | mA g₁ x = x}) ∧
    (∀ g₁ i, (S i).1.comap (mA g₁).symm.toRingHom = (S i).1) ∧
    ∀ (g₁ : HE.GK K) (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)),
      (∀ x : L, gh (algebraMap L _ x) = algebraMap L _ (mA g₁ x)) →
      ∃ e : E, π e = g₁ ∧ MarkingIntertwinesConj π.ker l S gh al e


theorem allGeneraRealization_of_genus_cases (h0 : LawGOn (· = 0)) (h1 : LawGOn (1 ≤ ·)) : LawGCore := by
  intro p l n g hp hl hpl hn
  rcases Nat.eq_zero_or_pos g with hg | hg
  · exact h0 p l n g hp hl hpl hn hg
  · exact h1 p l n g hp hl hpl hn hg

def GenusZeroRealizationTransfer : Prop := Law0Core → LawGOn (· = 0)

end HR
end G
end PadicSections
