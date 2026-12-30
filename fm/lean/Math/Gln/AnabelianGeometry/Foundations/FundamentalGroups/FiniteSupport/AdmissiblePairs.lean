import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open B HR

def Adm (l p : ℕ) : Prop :=
  l = 2 ∨ p % l = 1 ∨ p % l = l - 1

def FsPt {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
    (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) (u : ValuationSubring (HE.Cl K)) : Prop :=
  (∀ g, HE.InertAt g u → ∀ (σ : MarkedLineGaloisGroup l a) x, s g (σ x) = σ (s g x)) ∧
  ∃ d : ℕ, HE.DegIs p u d ∧ ∃ g : HE.GK K, HE.Fr p g u d ∧
    ∃ a' : Fin n → Option (kF (K := K) p), PtNorm a' ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (a' i) = a' i) ∧
    ∃ al : MarkedLineGaloisGroup l a' ≃ₜ* MarkedLineGaloisGroup l a, SecMark l a' a al ∧
    ∃ ph : MarkedLineTower l a' ≃+* MarkedLineTower l a', FixesLineCoordinate l a' ph ∧ ActsAsPowOnConstants l a' (p ^ d) ph ∧
      (∀ σ σ' : MarkedLineGaloisGroup l a', twIsConj ph σ σ' → ∀ x, (al σ') (s g x) = s g ((al σ) x)) ∧
      ∃ W' : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p))
          (AlgebraicClosure (RatFunc (kF (K := K) p))) l (ptS a'),
        SecOff l a' W' ∧ ∀ x, ph x ∈ W'.1 ↔ x ∈ W'.1

def IsCuspTypePlace {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K))
    (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) (i : Fin n) (u : ValuationSubring (HE.Cl K)) : Prop :=
  ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
    twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | OverPt (a i) V} _ W.1 ∧
    ∀ g, HE.act g u = u → ∀ x, s g x ∈ W.1 ↔ x ∈ W.1

def FiniteSupportHypotheses (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a))
    (S₀ : Set (ValuationSubring K)) (ty : ValuationSubring (HE.Cl K) → Option (Fin n)) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ Adm l p ∧ 3 ≤ n ∧ B.IsFunField ka K ∧
  PtNorm a ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧
  (∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) ∧
  (∀ g, FixesLineCoordinate l a (s g)) ∧ (∀ g (x : HE.Cl K), s g (cM l a x) = cM l a (g x)) ∧
  (∀ x : MarkedLineTower l a, IsOpen {g : HE.GK K | s g x = x}) ∧
  S₀.Finite ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ →
    (ty u = none → FsPt p l a s u) ∧ ∀ i, ty u = some i → IsCuspTypePlace l a s i u

def SectionFixesPlaceOfNonconstantCusp : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a))
    (S₀ : Set (ValuationSubring K)) (ty : ValuationSubring (HE.Cl K) → Option (Fin n)),
  FiniteSupportHypotheses p l n ka K a s S₀ ty → (∃ i x, a i = some x ∧ x ∉ HE.kSet (K := K) p) →
  ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
    ∀ g x, s g x ∈ W.1 ↔ x ∈ W.1

def TripodFiniteSupportTrichotomy : Prop :=
  ∀ (p l : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin 3 → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a))
    (S₀ : Set (ValuationSubring K)) (ty : ValuationSubring (HE.Cl K) → Option (Fin 3)),
  FiniteSupportHypotheses p l 3 ka K a s S₀ ty →
  {v : ValuationSubring K | ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u = v ∧
      HE.below u ∉ S₀ ∧ ty u ≠ none}.Finite ∨
  (∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
    twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) (ptS a) _ W.1 ∧ ∀ g x, s g x ∈ W.1 ↔ x ∈ W.1) ∨
  ∀ g ∈ HE.barPart (K := K) p ⊤, ∀ (σ : MarkedLineGaloisGroup l a) x, s g (σ x) = σ (s g x)

end FiniteSupportSections
end G
end PadicSections
