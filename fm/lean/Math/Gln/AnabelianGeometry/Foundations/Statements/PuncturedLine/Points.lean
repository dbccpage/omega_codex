import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PuncturedLine.SecondStageNormForm
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusLimit.Statement

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open Classical

variable {K : Type} [Field K]

def geometricallyDistinctPlaces {K1 : Type} [Field K1] (p : ℕ) (u u' : ValuationSubring (HE.Cl K1)) : Prop :=
  ∃ y : HE.Cl K1, (∀ g : HE.GK K1, GenusZeroPrimeToP.FixesConstants₂ p g → g y = y) ∧ ¬ (y ∈ u ↔ y ∈ u')

def hasLargePlaceSet {K1 : Type} [Field K1] (p l f0 b m : ℕ) (de : ℚ) (Si1 : Set (ValuationSubring K1)) {n : ℕ}
    (bU : PointsAtPlaces p K n) (z : Fin n → Option (HE.Cl K)) (ι : HE.Cl K1 ≃+* HE.Cl K)
    (P : ValuationSubring (HE.Cl K1) → Prop) : Prop :=
  ∃ X : Finset (ValuationSubring (HE.Cl K1)), (X : Set (ValuationSubring (HE.Cl K1))).Pairwise (geometricallyDistinctPlaces p) ∧
    de * ((p ^ lcmOrderModPrimePower p l f0 b : ℕ) : ℚ) ≤ X.card ∧ ∀ u1 ∈ X, u1 ∈ GenusZeroPrimeToP.closurePlacesOffSet Si1 ∧
      (∃ d : ℕ, HE.DegIs p u1 d ∧ d ∣ lcmOrderModPrimePower p l f0 b) ∧
      (∀ i, GenusZeroPrimeToP.RedEq p (u1.comap ι.symm.toRingHom) ((z i).map fun w => w ^ (p ^ m))
        (bU (u1.comap ι.symm.toRingHom) i)) ∧ P u1

def isExceptionalPlaceSet {K1 : Type} [Field K1] (S : Set (ValuationSubring K)) (Si1 : Set (ValuationSubring K1))
    (ι : HE.Cl K1 ≃+* HE.Cl K) : Prop :=
  Si1.Finite ∧ ∀ u1 : ValuationSubring (HE.Cl K1), u1 ≠ ⊤ →
    HE.below (u1.comap ι.symm.toRingHom) ∈ S → HE.below u1 ∈ Si1

def constantTupleMatch {K1 : Type} [Field K1] (p l f0 : ℕ) (V : Ultrafilter ℕ) (S : Set (ValuationSubring K))
    (Si1 : Set (ValuationSubring K1)) {n : ℕ} (bU : PointsAtPlaces p K n) (ι : HE.Cl K1 ≃+* HE.Cl K) : Prop :=
  isExceptionalPlaceSet S Si1 ι ∧ ∃ de : ℚ, 0 < de ∧ ∀ᶠ b in (V : Filter ℕ), ∃ z : Fin n → Option (HE.Cl K),
    (∀ i c, z i = some c → c ∈ HE.kSet (K := K) p) ∧ hasLargePlaceSet p l f0 b 0 de Si1 bU z ι fun _ => True

def nonconstantTupleMatch {K1 : Type} [Field K1] (p l f0 : ℕ) (V : Ultrafilter ℕ) (S : Set (ValuationSubring K))
    (Si1 : Set (ValuationSubring K1)) {n : ℕ} (bU : PointsAtPlaces p K n) (ι : HE.Cl K1 ≃+* HE.Cl K)
    (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ) : Prop :=
  isExceptionalPlaceSet S Si1 ι ∧ HR.PtNorm z ∧
  (∀ i c, z i = some c → ∃ y : HE.Cl K1, ι y = c ∧ ∀ g : HE.GK K1, GenusZeroPrimeToP.FixesConstants₂ p g → g y = y) ∧
  (∃ c, z j0 = some c ∧ c ∉ HE.kSet (K := K) p) ∧
  (∀ u1 ∈ GenusZeroPrimeToP.closurePlacesOffSet Si1, ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, (u1.comap ι.symm.toRingHom).valuation (GenusZeroPrimeToP.xOf z x) = 1) ∧
  ∃ de : ℚ, 0 < de ∧ ∀ᶠ b in (V : Filter ℕ), hasLargePlaceSet p l f0 b (M b) de Si1 bU z ι fun u1 =>
    ∃ a : ℕ, ∀ x0 ∈ GenusZeroPrimeToP.finiteCuspTriples n, x0.1.1 = 0 → x0.2.1 = j0 → x0.2.2.1 = 1 →
      (if negOneIsPowerModPrimePowers p l ∧ Odd a then
        (u1.comap ι.symm.toRingHom).valuation ((GenusZeroPrimeToP.xOf z x0 ^ (p ^ M b)) ^ (powReducedOrder p l b ^ a) *
          ((GenusZeroPrimeToP.xOf (bU (u1.comap ι.symm.toRingHom)) x0 : HR.kF (K := K) p) : HE.Cl K) - 1) < 1
      else (u1.comap ι.symm.toRingHom).valuation ((GenusZeroPrimeToP.xOf z x0 ^ (p ^ M b)) ^ (powReducedOrder p l b ^ a) -
          ((GenusZeroPrimeToP.xOf (bU (u1.comap ι.symm.toRingHom)) x0 : HR.kF (K := K) p) : HE.Cl K)) < 1)

def forallPointHypotheses (C : ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [Field K] (S : Set (ValuationSubring K))
    (bU : PointsAtPlaces p K n) (kl : KummerFamily K n) (V : Ultrafilter ℕ) (K1 : Type) [Field K1] [Algebra K K1]
    (ι : HE.Cl K1 ≃ₐ[K] HE.Cl K), Prop) : Prop :=
  ∀ (p l n : ℕ), p.Prime → l.Prime → p ≠ l → 3 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (S : Set (ValuationSubring K)), S.Finite → ∀ (bU : PointsAtPlaces p K n) (kl : KummerFamily K n),
    IsEquivariantPoints p S bU → IsKummerFamily p l S bU kl → ∀ V : Ultrafilter ℕ, (V : Filter ℕ) ≤ Filter.cofinite →
  ∀ (ka1 K1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Field K1] [Algebra ka1 K1]
    [Algebra K K1], B.IsFunField ka1 K1 → FiniteDimensional K K1 →
  (∃ a : ℕ, Nat.card ka1 = p ^ a ∧ ∃ b1 : ℕ, a ∣ lcmOrderModPrimePower p l (Nat.log p (Nat.card ka)) b1) →
  (∃ ζ : K1, IsPrimitiveRoot ζ l) → ∀ (S1 : Set (ValuationSubring K1)), S1.Finite →
  ∀ ι : HE.Cl K1 ≃ₐ[K] HE.Cl K, C p l n ka K S bU kl V K1 ι

def tupleMatchDichotomy : Prop :=
  forallPointHypotheses fun p l n ka K _ _ _ S bU kl V K1 _ _ ι =>
    (∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, tripleAlternativeOverExtension p l (Nat.log p (Nat.card ka)) V bU x ι) →
    ∃ Si1 : Set (ValuationSubring K1),
      constantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv ∨
      ∃ (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ),
        nonconstantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv z j0 M

def kummerConstantCaseOfConstantMatch : Prop :=
  forallPointHypotheses fun p l n ka K _ _ _ S bU kl V K1 _ _ ι => ∀ Si1 : Set (ValuationSubring K1),
    constantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv →
    ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ c g, GenusZeroPrimeToP.FixesConstants₂ p g → kl x c g = 1

def kummerFormOfNonconstantMatch : Prop :=
  forallPointHypotheses fun p l n ka K _ _ _ S bU kl V K1 _ _ ι => ∀ (Si1 : Set (ValuationSubring K1))
    (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ),
    nonconstantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv z j0 M →
    (∀ (g : HE.GK K) i, Option.map (⇑g) (z i) = z i) ∧
    ∀ c : ℕ, ∀ᶠ b in (V : Filter ℕ), ∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, ∀ g : HE.GK K, GenusZeroPrimeToP.FixesConstants₂ p g →
      ∀ w : HE.Cl K, w ^ (l ^ c) = GenusZeroPrimeToP.xOf z x → ∃ ζ : HR.kF (K := K) p,
        ((ζ : HR.kF (K := K) p) : HE.Cl K) = g w / w ∧ ζ ^ (l ^ c) = 1 ∧
        kl x c g = ((ζ ^ (p ^ M b) : HR.kF (K := K) p) : HE.Cl K)

def alignmentOfNonconstantMatch : Prop :=
  forallPointHypotheses fun p l n ka K _ _ _ S bU _ V K1 _ _ ι => ∀ (Si1 : Set (ValuationSubring K1))
    (z : Fin n → Option (HE.Cl K)) (j0 : Fin n) (M : ℕ → ℕ),
    nonconstantTupleMatch p l (Nat.log p (Nat.card ka)) V S Si1 bU ι.toRingEquiv z j0 M →
    ∃ Fb : HR.kF (K := K) p ≃+* HR.kF (K := K) p,
      (∃ u1 ∈ GenusZeroPrimeToP.closurePlacesOffSet S, (∀ x ∈ GenusZeroPrimeToP.finiteCuspTriples n, u1.valuation (GenusZeroPrimeToP.xOf z x) = 1) ∧
        ∀ i, GenusZeroPrimeToP.RedEq p u1 (z i) ((bU u1 i).map Fb.symm)) ∧
      ∀ c : ℕ, ∀ᶠ b in (V : Filter ℕ), ∀ ζ : HR.kF (K := K) p, ζ ^ (l ^ c) = 1 → Fb ζ = ζ ^ (p ^ M b)

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
