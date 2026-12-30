import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteSupport.SectionTrichotomy

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSupportSections

open FunctionFieldLFunctionRoots HR B

def IsSemilinearGaloisAction {K : Type} [Field K] (T : Type) [Field T] [Algebra (HE.Cl K) T]
    (s : HE.GK K → (T ≃+* T)) : Prop :=
  (∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) ∧
  (∀ g (x : HE.Cl K), s g (algebraMap (HE.Cl K) T x) = algebraMap (HE.Cl K) T (g x)) ∧
  (∀ x : T, IsOpen {g : HE.GK K | s g x = x})

def ElementsFromTripodTower {K : Type} [Field K] (p l : ℕ) (T : Type) [Field T] [Algebra (HE.Cl K) T] : Prop :=
  ∀ f : T, (∀ c : kF (K := K) p, f ≠ algebraMap (HE.Cl K) T (c : HE.Cl K)) →
    ∃ Em : MarkedLineTower l (a0 (kF (K := K) p)) →+* T, Em (tM l (a0 (kF (K := K) p))) = f ∧
      ∀ c : kF (K := K) p, Em (cM l (a0 (kF (K := K) p)) c) = algebraMap (HE.Cl K) T (c : HE.Cl K)

def LocalValuationCondition {K : Type} [Field K] (p : ℕ) (T : Type) [Field T] [Algebra (HE.Cl K) T]
    (s : HE.GK K → (T ≃+* T)) (S : Set (ValuationSubring K))
    (V : ValuationSubring (HE.Cl K) → ValuationSubring T) : Prop :=
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
    (V u).comap (algebraMap (HE.Cl K) T) = u ∧
    (∀ y ∈ V u, ∃ c : kF (K := K) p, (V u).valuation (y - algebraMap (HE.Cl K) T (c : HE.Cl K)) < 1) ∧
    ∀ g y, s g y ∈ V (HE.act g u) ↔ y ∈ V u

def ForAlmostAllPlaces {K : Type} [Field K] (S : Set (ValuationSubring K))
    (P : ValuationSubring (HE.Cl K) → Prop) : Prop :=
  {w : ValuationSubring K | ∃ u : ValuationSubring (HE.Cl K), u ≠ ⊤ ∧ HE.below u = w ∧
      w ∉ S ∧ ¬ P u}.Finite

def InvariantValuationRingExists : Prop :=
  ∀ (l p : ℕ), p.Prime → l.Prime → l ≠ p → Adm l p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (T : Type) [Field T] [Algebra (HE.Cl K) T] (s : HE.GK K → (T ≃+* T)), IsSemilinearGaloisAction T s →
  ElementsFromTripodTower (K := K) p l T → ∀ S : Set (ValuationSubring K), S.Finite → ∀ V, LocalValuationCondition p T s S V →
  ∃ (W : ValuationSubring T) (hW : ∀ x : HE.Cl K, algebraMap (HE.Cl K) T x ∈ W)
    (ev : W →+* HE.Cl K),
    (∀ g y, s g y ∈ W ↔ y ∈ W) ∧
    (∀ x : HE.Cl K, ev ⟨algebraMap (HE.Cl K) T x, hW x⟩ = x) ∧
    (∀ w : W, ev w = 0 ↔ W.valuation (w : T) < 1) ∧
    ∀ f : W, ForAlmostAllPlaces S (fun u => (V u).valuation ((f : T) - algebraMap (HE.Cl K) T (ev f)) < 1)

end FiniteSupportSections
end G
end PadicSections
