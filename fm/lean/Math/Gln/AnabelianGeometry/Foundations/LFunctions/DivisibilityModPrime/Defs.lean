import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.ExceptionalSet
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.DegreeOfPlaces

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

def kO (Om : Type) [Field Om] (p : ℕ) : Set Om := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}

def IsConstantsRingBijection (p : ℕ) (kk Om : Type) [Field kk] [Field Om] (ep : Om → AlgebraicClosure kk) : Prop :=
  Set.BijOn ep (kO Om p) Set.univ ∧ ep 1 = 1 ∧
    ∀ x ∈ kO Om p, ∀ y ∈ kO Om p, ep (x + y) = ep x + ep y ∧ ep (x * y) = ep x * ep y

open Classical in
def ioT {kk : Type} [Field kk] {p : ℕ} [Fact p.Prime] {om : TeichmullerMapData kk p} {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (x : PadicAlgCl p) : ZMod l :=
  if h : x ∈ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) then io ⟨x, h⟩ else 0

def ioP {kk : Type} [Field kk] {p : ℕ} [Fact p.Prime] {om : TeichmullerMapData kk p} {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (L : (PadicAlgCl p)[X])
    (hL : (L.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q)) : (ZMod l)[X] :=
  (L.toSubring _ hL).map io

section HH

variable {p : ℕ} [Fact p.Prime] {kk K Om : Type} [Field kk] [Field K] [Field Om] [Algebra K Om]

def chi (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Om → AlgebraicClosure kk) (y : Om) (g : Om ≃ₐ[K] Om) : ZMod l :=
  ioT io (om.om (ep (g y / y)))

def InO (g : Om ≃ₐ[K] Om) (w : ValuationSubring Om) : Prop :=
  (∀ a, g a ∈ w ↔ a ∈ w) ∧ ∀ a ∈ w, w.valuation (g a - a) < 1

def ContinuousModLCharacterSet (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Om → AlgebraicClosure kk) (y : Om) (S' : Set (ValuationSubring K)) :
    Set ((Om ≃ₐ[K] Om) → ZMod l) :=
  {ka | (∀ g : Om ≃ₐ[K] Om, ¬ (g y = y ∧ ∀ x ∈ kO Om p, g x = x) → ka g = 0) ∧
    (∀ h₁ h₂ : Om ≃ₐ[K] Om, (h₁ y = y ∧ ∀ x ∈ kO Om p, h₁ x = x) →
      (h₂ y = y ∧ ∀ x ∈ kO Om p, h₂ x = x) → ka (h₁ * h₂) = ka h₁ + ka h₂) ∧
    (∃ E : IntermediateField K Om, FiniteDimensional K E ∧
      ∀ h : Om ≃ₐ[K] Om, (∀ x ∈ E, h x = x) → ka h = 0) ∧
    (∀ w : ValuationSubring Om, w ≠ ⊤ → w.comap (algebraMap K Om) ∉ S' →
      ∀ h : Om ≃ₐ[K] Om, InO h w → ka h = 0) ∧
    ∀ g h : Om ≃ₐ[K] Om, (∀ x ∈ kO Om p, g x = x) → (h y = y ∧ ∀ x ∈ kO Om p, h x = x) →
      ka (g * h * g⁻¹) * chi om io ep y g = ka h}

def TwistedConjugationOperator (om : TeichmullerMapData kk p) {Q l : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Om → AlgebraicClosure kk) (y : Om) (ga : Om ≃ₐ[K] Om) :
    Module.End (ZMod l) ((Om ≃ₐ[K] Om) → ZMod l) :=
  chi om io ep y ga • LinearMap.funLeft (ZMod l) (ZMod l) (fun h => ga * h * ga⁻¹)

def Kills {l : ℕ} {A : Type} (P : Module.End (ZMod l) (A → ZMod l)) (B : (ZMod l)[X])
    (T : Set (A → ZMod l)) : Prop :=
  ∀ ka ∈ T, Polynomial.aeval P B ka = 0

end HH

def KummerGaloisData (p : ℕ) (kk K Om : Type) [Field kk] [Field K] [Field Om] [Algebra K Om]
    (Q : ℕ) (b : K) (ep : Om → AlgebraicClosure kk) (y : Om) (ga : Om ≃ₐ[K] Om) : Prop :=
  IsAlgClosed Om ∧ Algebra.IsAlgebraic K Om ∧ IsConstantsRingBijection p kk Om ep ∧ y ^ (Q - 1) = algebraMap K Om b ∧
    ∀ x ∈ kO Om p, ga x = x ^ Q

def CompatibleKummerGaloisData (p : ℕ) (kk K Om : Type) [Field kk] [Field K] [Field Om] [Algebra kk K] [Algebra K Om]
    (Q : ℕ) (b : K) (ep : Om → AlgebraicClosure kk) (y : Om) (ga : Om ≃ₐ[K] Om) : Prop :=
  KummerGaloisData p kk K Om Q b ep y ga ∧
    ∀ x : kk, ep (algebraMap K Om (algebraMap kk K x)) = algebraMap kk (AlgebraicClosure kk) x

def RamifiedSUnitLPolynomialModPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk K : Type) [Field kk] [Finite kk] [CharP kk p] [Field K] [Algebra kk K],
    B.IsFunField kk K → ∀ S : Set (ValuationSubring K), S.Finite → S.Nonempty →
      S ⊆ PlacesOverSubfield (K := K) kk → ∀ (om : TeichmullerMapData kk p) (n : ℕ), 1 ≤ n →
        ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) kk, v ∉ S → v.valuation b = 1) →
          (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card kk ^ n - 1)) →
          ∀ L : (PadicAlgCl p)[X], Belongs (K := K) kk om S (Nat.card kk ^ n) b L →
          ∀ hL : (L.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)),
          ∀ (Om : Type) [Field Om] [Algebra K Om] (ep : Om → AlgebraicClosure kk) (y : Om)
            (ga : Om ≃ₐ[K] Om), CompatibleKummerGaloisData p kk K Om (Nat.card kk ^ n) b ep y ga →
          ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ∣ N → ∃ l₀ : ℕ, ∀ l : ℕ, l.Prime → l₀ ≤ l →
            l ≡ 1 [MOD (Nat.card kk ^ n - 1)] →
            ∀ (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) →+* ZMod l),
              Kills (TwistedConjugationOperator om io ep y ga)
                ((ioP io L hL).reverse * (X ^ N - Polynomial.C ((Nat.card kk ^ n : ℕ) : ZMod l) ^ N))
                (ContinuousModLCharacterSet om io ep y S) ∧
              ∀ B' : (ZMod l)[X], Kills (TwistedConjugationOperator om io ep y ga) B' (ContinuousModLCharacterSet om io ep y ∅) →
                (ioP io L hL).reverse ∣ (X * B' * (X ^ N - 1)) ^ L.natDegree


def BelongingPolynomialUnique : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] (om : TeichmullerMapData k p)
    (S : Set (ValuationSubring K)) (Q : ℕ) (b : K) (L₁ L₂ : (PadicAlgCl p)[X]),
    Belongs (K := K) k om S Q b L₁ → Belongs (K := K) k om S Q b L₂ → L₁ = L₂

def AuxiliaryPrimeStatement₃ : Prop :=
  SUnitExceptionalSet.Over fun p _ K _ X => ∀ (om : TeichmullerMapData X.k p) (n : ℕ), 1 ≤ n → ∀ a, a ∉ SUnitExceptionalSet.ExSet X n →
    ∀ LV LU : (PadicAlgCl p)[X],
      Belongs (K := RatFunc X.k) X.k om (FourPuncturePlaces X.k X.c) (qq X ^ n) (fz X.k X.c fun w => (a w).val) LV →
      Belongs (K := K) X.k om X.S (qq X ^ n) (ba X n a) LU →
      (LV.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n)) ∧
      (LU.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n))

def TeichmullerRingMapToPrimeField : Prop :=
  ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] (om : TeichmullerMapData k p) (Q : ℕ), 2 ≤ Q →
    ∀ l : ℕ, l.Prime → l ≡ 1 [MOD (Q - 1)] → Nonempty (Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)

def ReversePolynomialDivisibility : Prop :=
  ∀ (F : Type) [Field F] (A C : F[X]) (q : F) (N d : ℕ), 1 ≤ N → A.coeff 0 = 1 → C.coeff 0 = 1 →
    A.reverse ∣ (X * (C.reverse * (X ^ N - Polynomial.C q ^ N)) * (X ^ N - 1)) ^ d →
    A ∣ (C * (1 - X ^ N) * (1 - (Polynomial.C q * X) ^ N)) ^ d

def SourceGaloisDataForLargePrimes : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∀ (K'' : IntermediateField K' (Cl K')) (X : Src K''), SrcAx p X → KummerClassPullback th j K'' X →
    ∀ (om : TeichmullerMapData X.k p) (n : ℕ), 1 ≤ n → ∀ a, a ∉ SUnitExceptionalSet.ExSet X n →
    ∀ LV LU : (PadicAlgCl p)[X],
      Belongs (K := RatFunc X.k) X.k om (FourPuncturePlaces X.k X.c) (qq X ^ n) (fz X.k X.c fun w => (a w).val) LV →
      Belongs (K := K'') X.k om X.S (qq X ^ n) (ba X n a) LU →
        ∃ (epU : Cl K' → AlgebraicClosure X.k) (yU : Cl K') (gaU : Cl K' ≃ₐ[K''] Cl K'),
          CompatibleKummerGaloisData p X.k K'' (Cl K') (qq X ^ n) (ba X n a) epU yU gaU ∧
        ∃ (epF : Cl (RatFunc F) → AlgebraicClosure X.k) (yF : Cl (RatFunc F))
          (gaF : Cl (RatFunc F) ≃ₐ[RatFunc F] Cl (RatFunc F)),
          KummerGaloisData p X.k (RatFunc F) (Cl (RatFunc F)) (qq X ^ n) (fz F c fun w => (a w).val) epF yF gaF ∧
          epF (algebraMap F (Cl (RatFunc F)) c) = algebraMap X.k (AlgebraicClosure X.k) X.c ∧
      ∃ l₀ : ℕ, ∀ l : ℕ, l.Prime → l₀ ≤ l → l ≡ 1 [MOD (qq X ^ n - 1)] →
        ∀ (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n)) →+* ZMod l) (B' : (ZMod l)[X]),
          Kills (TwistedConjugationOperator om io epU yU gaU) B' (ContinuousModLCharacterSet om io epU yU X.S) →
            Kills (TwistedConjugationOperator om io epF yF gaF) B' (ContinuousModLCharacterSet om io epF yF ∅)

def TransferStatement₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F kk : Type) [Field F] [Finite F] [CharP F p] [Field kk] [Finite kk]
    [CharP kk p] (c : F) (c' : kk) (om : TeichmullerMapData kk p) (n : ℕ) (a : Fin 3 → ℕ)
    (epF : Cl (RatFunc F) → AlgebraicClosure kk) (yF : Cl (RatFunc F))
    (gaF : Cl (RatFunc F) ≃ₐ[RatFunc F] Cl (RatFunc F)),
    KummerGaloisData p kk (RatFunc F) (Cl (RatFunc F)) (Nat.card kk ^ n) (fz F c a) epF yF gaF →
    epF (algebraMap F (Cl (RatFunc F)) c) = algebraMap kk (AlgebraicClosure kk) c' →
    ∃ (epV : Cl (RatFunc kk) → AlgebraicClosure kk) (yV : Cl (RatFunc kk))
      (gaV : Cl (RatFunc kk) ≃ₐ[RatFunc kk] Cl (RatFunc kk)),
      CompatibleKummerGaloisData p kk (RatFunc kk) (Cl (RatFunc kk)) (Nat.card kk ^ n) (fz kk c' a) epV yV gaV ∧
      ∀ (l : ℕ) (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) →+* ZMod l) (B' : (ZMod l)[X]),
        Kills (TwistedConjugationOperator om io epF yF gaF) B' (ContinuousModLCharacterSet om io epF yF ∅) →
        Kills (TwistedConjugationOperator om io epV yV gaV) B' (ContinuousModLCharacterSet om io epV yV ∅)

end LFunctionModPrime
end G
end PadicSections
