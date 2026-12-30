import Mathlib

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.D

open Matrix Finset

noncomputable section

def sortedMinor {S : Type*} [CommRing S] {R : ℕ} (m : ℕ) (B : Matrix (Fin R) (Fin R) S)
    (I J : Finset (Fin R)) : S :=
  if h : I.card = m ∧ J.card = m then
    (Matrix.of fun a b : Fin m => B (I.orderEmbOfFin h.1 a) (J.orderEmbOfFin h.2 b)).det
  else 0

def insertionSign {S : Type*} [CommRing S] {R : ℕ} (J' : Finset (Fin R)) (j : Fin R) : S :=
  (-1) ^ (J'.filter (· < j)).card

def dualNumberMatrix {K : Type*} [CommRing K] {R : ℕ} (B0 B1 : Matrix (Fin R) (Fin R) K) :
    Matrix (Fin R) (Fin R) (DualNumber K) :=
  Matrix.of fun a b => TrivSqZeroExt.inl (B0 a b) + DualNumber.eps * TrivSqZeroExt.inl (B1 a b)

def minorEpsCoeff {K : Type*} [CommRing K] {R : ℕ} (m : ℕ) (B0 B1 : Matrix (Fin R) (Fin R) K)
    (I J : Finset (Fin R)) : K :=
  (sortedMinor m (dualNumberMatrix B0 B1) I J).snd

def minorColumnReplaceSum {K : Type*} [CommRing K] {R : ℕ} (m : ℕ) (B0 B1 : Matrix (Fin R) (Fin R) K)
    (I J : Finset (Fin R)) : K :=
  if h : I.card = m ∧ J.card = m then
    ∑ c : Fin m, ((Matrix.of fun a b : Fin m => B0 (I.orderEmbOfFin h.1 a) (J.orderEmbOfFin h.2 b)).updateCol c
      (fun a => B1 (I.orderEmbOfFin h.1 a) (J.orderEmbOfFin h.2 c))).det
  else 0

def minorKernelIdentity : Prop :=
  ∀ (S : Type) [CommRing S] (R m : ℕ) (B : Matrix (Fin R) (Fin R) S) (r : Fin R → S),
    B *ᵥ r = 0 → ∀ I J' : Finset (Fin R), I.card = m + 1 → J'.card = m →
      ∑ j ∈ J'ᶜ, insertionSign J' j * r j * sortedMinor (m + 1) B I (insert j J') = 0

def firstOrderMinorKernelIdentity : Prop :=
  ∀ (K : Type) [CommRing K] (R m : ℕ) (B0 B1 : Matrix (Fin R) (Fin R) K) (r0 r1 : Fin R → K),
    B0 *ᵥ r0 = 0 → B0 *ᵥ r1 + B1 *ᵥ r0 = 0 →
    (∀ I J : Finset (Fin R), sortedMinor (m + 1) B0 I J = 0) →
    ∀ I J' : Finset (Fin R), I.card = m + 1 → J'.card = m →
      ∑ j ∈ J'ᶜ, insertionSign J' j * r0 j * minorEpsCoeff (m + 1) B0 B1 I (insert j J') = 0

def minorEpsCoeffEqSum : Prop :=
  ∀ (K : Type) [CommRing K] (R m : ℕ) (B0 B1 : Matrix (Fin R) (Fin R) K) (I J : Finset (Fin R)),
    minorEpsCoeff m B0 B1 I J = minorColumnReplaceSum m B0 B1 I J

def firstOrderMinorKernelIdentitySum : Prop :=
  ∀ (K : Type) [CommRing K] (R m : ℕ) (B0 B1 : Matrix (Fin R) (Fin R) K) (r0 r1 : Fin R → K),
    B0 *ᵥ r0 = 0 → B0 *ᵥ r1 + B1 *ᵥ r0 = 0 →
    (∀ I J : Finset (Fin R), sortedMinor (m + 1) B0 I J = 0) →
    ∀ I J' : Finset (Fin R), I.card = m + 1 → J'.card = m →
      ∑ j ∈ J'ᶜ, insertionSign J' j * r0 j * minorColumnReplaceSum (m + 1) B0 B1 I (insert j J') = 0

def minorsVanishOfKerRank : Prop :=
  ∀ (K : Type) [Field K] (R g : ℕ) (B0 : Matrix (Fin R) (Fin R) K),
    R - g ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' B0)) →
    ∀ I J : Finset (Fin R), sortedMinor (g + 1) B0 I J = 0

def firstOrderMinorIdentityOfKerRank : Prop :=
  ∀ (K : Type) [Field K] (R g : ℕ) (B0 B1 : Matrix (Fin R) (Fin R) K) (r0 r1 : Fin R → K),
    R - g ≤ Module.finrank K (LinearMap.ker (Matrix.toLin' B0)) →
    B0 *ᵥ r0 = 0 → B0 *ᵥ r1 + B1 *ᵥ r0 = 0 →
    ∀ I J' : Finset (Fin R), I.card = g + 1 → J'.card = g →
      (∑ j ∈ J'ᶜ, insertionSign J' j * r0 j * minorEpsCoeff (g + 1) B0 B1 I (insert j J') = 0) ∧
      ∑ j ∈ J'ᶜ, insertionSign J' j * r0 j * minorColumnReplaceSum (g + 1) B0 B1 I (insert j J') = 0

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.D
