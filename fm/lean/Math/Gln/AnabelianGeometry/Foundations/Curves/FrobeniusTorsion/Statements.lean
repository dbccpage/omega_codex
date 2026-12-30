import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs

namespace PadicSections
namespace G

open B WeilBoundSetting Polynomial

def MatrixNewtonIdentities : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
  (k : ℕ), k ≤ n → (k : R) * A.charpoly.coeff (n - k) =
    -∑ i ∈ Finset.range k, A.charpoly.coeff (n - k + i + 1) * (A ^ (i + 1)).trace

def PolynomialNewtonIdentities : Prop := ∀ (P : ℤ[X]) (n : ℕ) (t : ℕ → ℤ), P.Monic → P.natDegree = n →
  (∀ j : ℕ, 1 ≤ j → ((complexRoots P).map (· ^ j)).sum = ((t j : ℤ) : ℂ)) →
  ∀ k : ℕ, k ≤ n → (k : ℤ) * P.coeff (n - k) =
    -∑ i ∈ Finset.range k, P.coeff (n - k + i + 1) * t (i + 1)

def WeilPolynomialReciprocity : Prop := ∀ (P : ℤ[X]) (Q : ℕ), 1 ≤ Q → P.Monic →
  (∀ α ∈ complexRoots P, ‖α‖ ^ 2 = (Q : ℝ)) →
  P.comp (C (Q : ℤ) * X) = C (P.coeff 0) * P.reverse

def NewtonCharpolyModOfPowerSums : Prop := ∀ (l c n : ℕ), l.Prime → 1 ≤ c →
  ∀ (A : Matrix (Fin n) (Fin n) (ZMod (l ^ (c + padicValNat l n.factorial)))) (P : ℤ[X])
    (t : ℕ → ℤ), P.Monic → P.natDegree = n →
  (∀ k : ℕ, k ≤ n → (k : ℤ) * P.coeff (n - k) =
    -∑ i ∈ Finset.range k, P.coeff (n - k + i + 1) * t (i + 1)) →
  (∀ j : ℕ, 1 ≤ j → j ≤ n → (A ^ j).trace = ((t j : ℤ) : ZMod _)) →
  (A.map (ZMod.castHom (pow_dvd_pow l (Nat.le_add_right c _)) (ZMod (l ^ c)))).charpoly =
    P.map (Int.castRingHom (ZMod (l ^ c)))

def CharpolyOfReciprocalMatrix : Prop := ∀ (R : Type) [CommRing R] (n : ℕ) (M N : Matrix (Fin n) (Fin n) R)
  (q : R) (P : R[X]), Even n → IsUnit q → N * M = q • (1 : Matrix (Fin n) (Fin n) R) →
  N.charpoly = P → P.comp (C q * X) = C (P.coeff 0) * P.reverse → M.charpoly = P

def TorsionBasisLifts : Prop := ∀ (G : Type) [AddCommGroup G] (S : AddSubgroup G) (l c n : ℕ),
  l.Prime → 1 ≤ c → (∀ x ∈ S, ∃ y ∈ S, l • y = x) → ∀ x : Fin n → G,
  (∀ i, x i ∈ S ∧ (l ^ c : ℕ) • x i = 0) →
  (∀ a : Fin n → ℤ, ∑ i, a i • x i = 0 → ∀ i, ((l ^ c : ℕ) : ℤ) ∣ a i) →
  (∀ y ∈ S, (l ^ c : ℕ) • y = 0 → ∃ a : Fin n → ℤ, y = ∑ i, a i • x i) →
  ∀ v : ℕ, ∃ y : Fin n → G, (∀ i, y i ∈ S ∧ (l ^ (c + v) : ℕ) • y i = 0 ∧ (l ^ v : ℕ) • y i = x i) ∧
    (∀ a : Fin n → ℤ, ∑ i, a i • y i = 0 → ∀ i, ((l ^ (c + v) : ℕ) : ℤ) ∣ a i) ∧
    (∀ z ∈ S, (l ^ (c + v) : ℕ) • z = 0 → ∃ a : Fin n → ℤ, z = ∑ i, a i • y i)

def PicZeroDivisibleByPrimeNeChar : Prop := ∀ (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (g d : ℕ)
  (s : ConstantPreservingAut₃ k L), Frob p k L g d s → ∀ l : ℕ, l.Prime → l ≠ p →
  ∀ x ∈ pic0Set k L, ∃ y ∈ pic0Set k L, l • y = x

def TraceFormulaOnTorsionBasis : Prop := FrobeniusTraceFormula.TraceFormulaModPrimePower → ∀ (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L]
  (g d : ℕ) (s : ConstantPreservingAut₃ k L), Frob p k L g d s → ∀ (l c : ℕ), l.Prime → l ≠ p → 1 ≤ c →
  ∀ (x : Fin (2 * g) → Pic k L) (M : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
    (∀ i, x i ∈ pic0Set k L ∧ (l ^ c : ℕ) • x i = 0) →
    (∀ a : Fin (2 * g) → ℤ, ∑ i, a i • x i = 0 → ∀ i, ((l ^ c : ℕ) : ℤ) ∣ a i) →
    (∀ y ∈ pic0Set k L, (l ^ c : ℕ) • y = 0 → ∃ a : Fin (2 * g) → ℤ, y = ∑ i, a i • x i) →
    (∀ j, Pic.push s (x j) = ∑ i, M i j • x i) →
    ∃ N : Matrix (Fin (2 * g)) (Fin (2 * g)) (ZMod (l ^ c)),
      N * M.map (Int.cast : ℤ → ZMod (l ^ c)) = ((p ^ d : ℕ) : ZMod (l ^ c)) • 1 ∧
      ∀ j : ℕ, 1 ≤ j → (PlacesFixedByIterate s j).Finite ∧
        (N ^ j).trace = 1 + ((p ^ d : ℕ) : ZMod (l ^ c)) ^ j - (((PlacesFixedByIterate s j).ncard : ℕ) : ZMod (l ^ c))

end G
end PadicSections
