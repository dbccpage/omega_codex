import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerLiftProperties

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

def WRes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p),
    IsAdditiveModMaximalIdeal om → ∀ (q : ℕ), q = Nat.card k →
    ∃ π : TeichmullerWittSubring k om q →+* k, (∀ a, π (tk om q a) = a) ∧
      ∀ w, π w = 0 → ∃ v, w = (p : TeichmullerWittSubring k om q) * v

def RedEx : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (om : TeichmullerMapData k p) (q : ℕ) (Fs : Finset k)
    (Fb : Polynomial (Polynomial k)) (κ : ℕ), ∃ r, RedSpec om q κ Fs Fb r

def FrobeniusLiftCongruence : Prop :=
  ∀ (R : Type) [CommRing R] (p q : ℕ), p.Prime → (∃ f, 1 ≤ f ∧ q = p ^ f) →
    (∀ c : R, ∃ b, c ^ q - c = (p : R) * b) → ∀ Y : Finset R,
    ∀ si : A0 R Y →+* A0 R Y, si (yA R Y) = yA R Y ^ q →
    (∀ r : R, si (algebraMap R[X] (A0 R Y) (C r)) = algebraMap R[X] (A0 R Y) (C r)) →
    ∀ a, ∃ b, si a - a ^ q = (p : A0 R Y) * b

def MonicLiftIsMonic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (om : TeichmullerMapData k p) (q : ℕ) (Fs : Finset k)
    (Fb : Polynomial (Polynomial k)) (κ : ℕ), Fb.Monic → (LevelPolynomialLift om q κ Fs Fb).Monic

def DerUnit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ (y : K) (Fs : Finset k) (th : K) (Fb : Polynomial (Polynomial k)),
    MDb k y Fs th Fb → ∀ om : TeichmullerMapData k p, ∀ (q : ℕ), q = Nat.card k →
    ∀ π : TeichmullerWittSubring k om q →+* k, (∀ a, π (tk om q a) = a) → (∀ w, π w = 0 → ∃ v, w = (p : TeichmullerWittSubring k om q) * v) →
    ∀ κ, IsUnit (aeval (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb)) (derivative (LevelPolynomialLift om q κ Fs Fb)))

end TeichmullerLiftProperties
end G
end PadicSections
