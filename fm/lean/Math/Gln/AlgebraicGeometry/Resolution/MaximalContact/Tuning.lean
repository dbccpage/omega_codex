import Mathlib
import Gln.AlgebraicGeometry.Resolution.Derivations.DerivativeIdealSheaf
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.ForMathlib.AffineOpens
import Gln.AlgebraicGeometry.Resolution.ForMathlib.Ideal
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open AlgebraicGeometry CategoryTheory

namespace Hironaka

variable {X : Scheme.{u}}

def OrderLE (I : X.IdealSheafData) (m : ℕ) : Prop :=
  ∀ x : X, orderAt I x ≤ (m : ℕ∞)

theorem orderLE_iff (I : X.IdealSheafData) (m : ℕ) :
    OrderLE I m ↔ ∀ x : X, orderAt I x ≤ (m : ℕ∞) := Iff.rfl

structure MaxOrderEq (I : X.IdealSheafData) (m : ℕ) : Prop where
  orderLE : OrderLE I m
  coSupport_nonempty : (coSupport I m).Nonempty

def lcmUpTo (m : ℕ) : ℕ := (List.range' 1 m).foldr Nat.lcm 1

theorem lcmUpTo_eq (m : ℕ) : lcmUpTo m = (List.range' 1 m).foldr Nat.lcm 1 := rfl

theorem lcmUpTo_one : lcmUpTo 1 = 1 := rfl

def tuneExp (m : ℕ) : ℕ := if m ≤ 1 then 1 else (m - 1) * lcmUpTo m

theorem tuneExp_of_le_one {m : ℕ} (h : m ≤ 1) : tuneExp m = 1 := by
  show (if m ≤ 1 then 1 else (m - 1) * lcmUpTo m) = 1
  exact if_pos h

theorem tuneExp_of_two_le {m : ℕ} (h : 2 ≤ m) : tuneExp m = (m - 1) * lcmUpTo m := by
  show (if m ≤ 1 then 1 else (m - 1) * lcmUpTo m) = (m - 1) * lcmUpTo m
  exact if_neg (by omega)

theorem tuneExp_one : tuneExp 1 = 1 := tuneExp_of_le_one le_rfl

noncomputable def tunedSheaf (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) : X.IdealSheafData :=
  ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
    ((List.range m).map (fun j => derivIdealSheafIter k p j I ^ (c.1 j))).prod

theorem tunedSheaf_eq (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) :
    tunedSheaf k p I m s =
      ⨆ c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j},
        ((List.range m).map (fun j => derivIdealSheafIter k p j I ^ (c.1 j))).prod := rfl

noncomputable def tuned (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : X.IdealSheafData :=
  tunedSheaf k p I m (tuneExp m)

theorem tuned_eq (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m : ℕ) : tuned k p I m = tunedSheaf k p I m (tuneExp m) := rfl

def TunedSheafSuccLeStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, tunedSheaf k p I m (s + 1) ≤ tunedSheaf k p I m s

def TunedSheafMulLeStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s t : ℕ, tunedSheaf k p I m s * tunedSheaf k p I m t ≤ tunedSheaf k p I m (s + t)

def DerivTunedSheafSuccStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, derivIdealSheaf k p (tunedSheaf k p I m (s + 1)) = tunedSheaf k p I m s

def DerivIterPredTunedSheafStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, 1 ≤ s →
      derivIdealSheafIter k p (s - 1) (tunedSheaf k p I m s) =
        derivIdealSheafIter k p (m - 1) I

def DerivIterMulDerivLeTunedSheafStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, 1 ≤ s →
      derivIdealSheafIter k p (s - 1) (tunedSheaf k p I m s) *
          derivIdealSheaf k p (tunedSheaf k p I m s) ≤ tunedSheaf k p I m s

def TunedSheafMulEqStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ r t : ℕ, (m - 1) * lcmUpTo m ≤ t →
      tunedSheaf k p I m (r * lcmUpTo m) * tunedSheaf k p I m t =
        tunedSheaf k p I m (r * lcmUpTo m + t)

def TunedSheafPowStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ j : ℕ, 1 ≤ j →
      tunedSheaf k p I m (r * lcmUpTo m) ^ j = tunedSheaf k p I m (j * (r * lcmUpTo m))

def DerivIterTunedSheafPowLeStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ r : ℕ, m - 1 ≤ r → ∀ i : ℕ, i < r * lcmUpTo m →
      derivIdealSheafIter k p i (tunedSheaf k p I m (r * lcmUpTo m)) ^ (r * lcmUpTo m) ≤
        tunedSheaf k p I m (r * lcmUpTo m) ^ (r * lcmUpTo m - i)

def TunedSheafOrderStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, 1 ≤ s →
      coSupport (tunedSheaf k p I m s) s = coSupport I m ∧ OrderLE (tunedSheaf k p I m s) s

theorem TunedSheafOrderStatement.apply (h : TunedSheafOrderStatement.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : MaxOrderEq I m) (s : ℕ) (hs : 1 ≤ s) :
    coSupport (tunedSheaf k p I m s) s = coSupport I m ∧ OrderLE (tunedSheaf k p I m s) s :=
  h k X p I m hm hmax s hs

theorem TunedSheafOrderStatement.coSupport_eq (h : TunedSheafOrderStatement.{u}) (k : Type u)
    [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : MaxOrderEq I m) (s : ℕ) (hs : 1 ≤ s) :
    coSupport (tunedSheaf k p I m s) s = coSupport I m :=
  (h k X p I m hm hmax s hs).1

theorem TunedSheafOrderStatement.orderLE (h : TunedSheafOrderStatement.{u}) (k : Type u) [Field k]
    [CharZero k] [IsNoetherianRing k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : MaxOrderEq I m) (s : ℕ) (hs : 1 ≤ s) :
    OrderLE (tunedSheaf k p I m s) s :=
  (h k X p I m hm hmax s hs).2

def IsMarkedIffOfLeTunedSheafStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ s : ℕ, 1 ≤ s → ∀ J : X.IdealSheafData, I ^ s ≤ J → J ≤ tunedSheaf k p I m (m * s) →
      ∀ (E : List X.IdealSheafData) (d : BlowupData X),
        (d.IsMarked p I m E ↔ d.IsMarked p J (m * s) E) ∧
        (d.IsMarked p I m E → ∀ i : ℕ, i ≤ d.length →
          coSupport (d.ctrlIdeal J (m * s) i) (m * s) = coSupport (d.ctrlIdeal I m i) m)

def IsMarkedTunedIffStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsNoetherianRing k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ), 1 ≤ m → MaxOrderEq I m →
    ∀ (E : List X.IdealSheafData) (d : BlowupData X),
      (d.IsMarked p I m E ↔ d.IsMarked p (tuned k p I m) (tuneExp m) E) ∧
      (d.IsMarked p I m E → ∀ i : ℕ, i ≤ d.length →
        coSupport (d.ctrlIdeal (tuned k p I m) (tuneExp m) i) (tuneExp m) =
          coSupport (d.ctrlIdeal I m i) m) ∧
      (derivIdealSheafIter k p (tuneExp m - 1) (tuned k p I m) *
          derivIdealSheaf k p (tuned k p I m) ≤ tuned k p I m) ∧
      (∀ i : ℕ, i < tuneExp m →
        derivIdealSheafIter k p i (tuned k p I m) ^ tuneExp m ≤
          tuned k p I m ^ (tuneExp m - i))

structure TuningFacts : Prop where
  isMarked_tuned_iff : IsMarkedTunedIffStatement.{u}
  tunedSheaf_succ_le : TunedSheafSuccLeStatement.{u}
  tunedSheaf_mul_le : TunedSheafMulLeStatement.{u}
  derivIdealSheaf_tunedSheaf_succ : DerivTunedSheafSuccStatement.{u}
  derivIdealSheafIter_pred_tunedSheaf : DerivIterPredTunedSheafStatement.{u}
  derivIdealSheafIter_mul_derivIdealSheaf_le_tunedSheaf : DerivIterMulDerivLeTunedSheafStatement.{u}
  tunedSheaf_mul_eq : TunedSheafMulEqStatement.{u}
  tunedSheaf_pow : TunedSheafPowStatement.{u}
  derivIdealSheafIter_tunedSheaf_pow_le : DerivIterTunedSheafPowLeStatement.{u}
  coSupport_tunedSheaf_eq_and_orderLE : TunedSheafOrderStatement.{u}
  isMarked_iff_of_pow_le_of_le_tunedSheaf : IsMarkedIffOfLeTunedSheafStatement.{u}

end Hironaka
