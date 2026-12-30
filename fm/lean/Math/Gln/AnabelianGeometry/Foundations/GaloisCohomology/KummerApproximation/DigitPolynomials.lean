import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerApproximation.CyclotomicField
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.FourRamifiedPoints

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

def digitPolynomialRoots (p : ℕ) : Set (HR.kF (K := K) p) :=
  {t | ∃ d e : ℕ, d ≤ p - 1 ∧ e ≤ p - 1 ∧ (∃ s : HR.kF (K := K) p, digitPolynomial p d e s ≠ 0) ∧
    digitPolynomial p d e t = 0}

def basePDigit (p l b A i : ℕ) : ℕ := A * ((p ^ orderModPrimePow p l b - 1) / l ^ b) / p ^ i % p

def digitPolynomialProduct (p l b A B : ℕ) {F : Type} [Field F] (t : F) : F :=
  ∏ i ∈ Finset.range (orderModPrimePow p l b), (digitPolynomial p (basePDigit p l b A i) (basePDigit p l b B i) t *
    digitPolynomial p (p - 1 - basePDigit p l b A i) (p - 1 - basePDigit p l b B i) t) ^ (p ^ i)

def s2Free (p : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n)
    (x : Fin n × Fin n × Fin n) : Prop :=
  ∃ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S, GenusZeroPrimeToP.xOf (bU u) x ∉ digitPolynomialRoots (K := K) p

def DigitProductReciprocity (p l : ℕ) (S : Set (ValuationSubring K)) {n : ℕ} (bU : PointsAtPlaces p K n) : Prop :=
  ∃ Si : Set (ValuationSubring K), Si.Finite ∧ S ⊆ Si ∧ ∃ b0 : ℕ,
  (∃ u0 ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, ∃ d0 : ℕ, HE.DegIs p u0 d0 ∧ d0 ∣ orderModPrimePow p l b0) ∧
  ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, s2Free p S bU x →
    (∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet Si, GenusZeroPrimeToP.xOf (bU u) x ∉ digitPolynomialRoots (K := K) p) ∧
    ∀ b : ℕ, b0 ≤ b → ∀ b' : ℕ, b ≤ b' → ∀ A A' : ℕ, 0 < A → A < l ^ b' → 0 < A' → A' < l ^ b' →
    ∀ (kb : Subfield (cyclotomicLayerField (K := K) l b)) [Finite kb], B.IsFunField kb (cyclotomicLayerField (K := K) l b) →
    ∀ U : B.HPlace kb (cyclotomicLayerField (K := K) l b) → ValuationSubring (HE.Cl K),
      (∀ V, U V ≠ ⊤ ∧ (U V).comap (algebraMap (cyclotomicLayerField (K := K) l b) (HE.Cl K)) = V.1) →
    ∀ (a : cyclotomicLayerField (K := K) l b) (D : B.HDiv kb (cyclotomicLayerField (K := K) l b)), a ≠ 0 →
      B.IsDivOf kb (cyclotomicLayerField (K := K) l b) a D →
      (∀ V : B.HPlace kb (cyclotomicLayerField (K := K) l b),
        V.1.comap (algebraMap K (cyclotomicLayerField (K := K) l b)) ∈ Si → V.1.valuation (a - 1) < 1) →
      ∃ k : ℕ, (∏ V ∈ D.support, (digitPolynomialProduct p l b' A A' (GenusZeroPrimeToP.xOf (bU (U V)) x) ^
        ((Nat.card (IsLocalRing.ResidueField V.1) - 1) / (p ^ orderModPrimePow p l b - 1))) ^ (D V)) ^ (l ^ k) = 1

def DigitProductReciprocityStatement (RP : RepresentationClauseType) : Prop :=
  NoE fun p l K _ S n bU kl => IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → RP p l K S n bU → DigitProductReciprocity p l S bU

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
