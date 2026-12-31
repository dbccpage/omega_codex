import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def SecMark {k₁ k₂ : Type} [Field k₁] [Field k₂] (l : ℕ) {n : ℕ} (a₁ : Fin n → Option k₁)
    (a₂ : Fin n → Option k₂) (al : MarkedLineGaloisGroup l a₁ ≃ₜ* MarkedLineGaloisGroup l a₂) : Prop :=
  ∀ i, ∃ W₁ : towerPlace k₁ (RatFunc k₁) (AlgebraicClosure (RatFunc k₁)) l (ptS a₁),
    twOverSet k₁ (RatFunc k₁) {V | OverPt (a₁ i) V} _ W₁.1 ∧
    ∃ W₂ : towerPlace k₂ (RatFunc k₂) (AlgebraicClosure (RatFunc k₂)) l (ptS a₂),
      twOverSet k₂ (RatFunc k₂) {V | OverPt (a₂ i) V} _ W₂.1 ∧
      (twStab W₁).map al.toMulEquiv.toMonoidHom = twStab W₂

def SecOff {k' : Type} [Field k'] (l : ℕ) {n : ℕ} (a : Fin n → Option k')
    (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a)) : Prop :=
  ¬ twOverSet k' (RatFunc k') (ptS a) _ W.1

def SecWith (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
    Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ a : Fin n → Option (HE.Cl K), PtNorm a → (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) →
    (∃ i x, a i = some x ∧ x ∉ HE.kSet (K := K) p) →
  ∀ s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a),
    (∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) →
    (∀ g, FixesLineCoordinate l a (s g)) → (∀ g (x : HE.Cl K), s g (cM l a x) = cM l a (g x)) →
    (∀ x : MarkedLineTower l a, IsOpen {g : HE.GK K | s g x = x}) →
  ∀ S₀ : Set (ValuationSubring K), S₀.Finite →
    (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → ∀ g, HE.InertAt g u →
      ∀ (σ : MarkedLineGaloisGroup l a) x, s g (σ x) = σ (s g x)) →
  ∀ PL : Set (ValuationSubring (HE.Cl K)), P p K S₀ PL →
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ g : HE.GK K, HE.Fr p g u d ∧
    ∃ a' : Fin n → Option (kF (K := K) p), PtNorm a' ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (a' i) = a' i) ∧
    ∃ al : MarkedLineGaloisGroup l a' ≃ₜ* MarkedLineGaloisGroup l a, SecMark l a' a al ∧
    ∃ ph : MarkedLineTower l a' ≃+* MarkedLineTower l a', FixesLineCoordinate l a' ph ∧ ActsAsPowOnConstants l a' (p ^ d) ph ∧
      (∀ σ σ' : MarkedLineGaloisGroup l a', twIsConj ph σ σ' → ∀ x, (al σ') (s g x) = s g ((al σ) x)) ∧
      ∃ W' : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p)) (AlgebraicClosure (RatFunc (kF (K := K) p)))
          l (ptS a'), SecOff l a' W' ∧ ∀ x, ph x ∈ W'.1 ↔ x ∈ W'.1) →
  ∃! W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
    SecOff l a W ∧ ∀ g x, s g x ∈ W.1 ↔ x ∈ W.1

def SectionCorollaryDensePlaces : Prop :=
  SecWith fun p K _ S₀ PL => (∀ u ∈ PL, HE.below u ∉ S₀) ∧ IsDensePlaceSet p PL

def SectionCorollaryAllPlacesOff : Prop :=
  SecWith fun _ K _ S₀ PL => PL = GenusZeroPrimeToP.closurePlacesOffSet S₀

end HR
end G
end PadicSections
