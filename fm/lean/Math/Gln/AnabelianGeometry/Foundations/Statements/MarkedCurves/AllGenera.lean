import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroReduction

noncomputable section

open Pointwise

namespace PadicSections
namespace G
namespace HR

open B

section LawG

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def IsInertiaMarking {n : ℕ} (F : Subgroup E) (c : Fin n → F) (l : ℕ) (S : Fin n → HPlace k L)
    (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F) : Prop :=
  ∀ i, ∃ W : towerPlace k L A l (Set.range S), twOverSet k L {S i} _ W.1 ∧
    ∃ f : F, (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj f • (Subgroup.zpowers (c i)).topologicalClosure

def MarkingIntertwinesConj {n : ℕ} (F : Subgroup E) (l : ℕ) (S : Fin n → HPlace k L)
    (ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)) (al : towerGaloisGroup₂ k L A l (Set.range S) ≃ₜ* F)
    (e : E) : Prop :=
  ∀ σ σ', twIsConj ph σ σ' → ((al σ' : F) : E) = e * (al σ : E) * e⁻¹

def KeepsS {n : ℕ} (l : ℕ) (S : Fin n → HPlace k L)
    (ph : twT k L A l (Set.range S) ≃+* twT k L A l (Set.range S)) : Prop :=
  ∀ i (W : ValuationSubring (twT k L A l (Set.range S))),
    twOverSet k L {S i} _ W ↔ twOverSet k L {S i} _ (W.comap ph.toRingHom)

def IsHyperbolicCurveData (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {n : ℕ} (g : ℕ)
    (S : Fin n → HPlace k L) : Prop :=
  IsFunField k L ∧ IsGenus k L (g : ℤ) ∧ Function.Injective S ∧ twHypS (Set.range S) ∧ IsAlgClosed A ∧
    Algebra.IsAlgebraic L A

end LawG

def LawGCore : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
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

end HR
end G
end PadicSections
