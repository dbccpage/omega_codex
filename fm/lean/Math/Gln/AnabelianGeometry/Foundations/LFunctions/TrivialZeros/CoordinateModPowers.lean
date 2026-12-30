import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.GeometricKernel
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.EqualClasses
import Gln.AnabelianGeometry.Foundations.Statements.Places.SmallerCurve
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.TwoRoots
import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceDegrees
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.AbelianStatements
import Gln.AnabelianGeometry.Foundations.Statements.Places.RationalSubfield
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.RationalFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.Collineations
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.CoordinateChange
import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.DegreeZeroDivisors
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

namespace PadicSections
namespace G
namespace TrivialZeroRoots

open B HR AffineCurveCorrespondences EulerProductAndPowerSums FunctionFieldLFunctionRoots Polynomial Classical

def IsArchimedeanValuation {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) : Prop := ∀ x y : Ω, 𝒪.valuation x < 1 → y ≠ 0 → ∃ n : ℕ, 𝒪.valuation (x ^ n) < 𝒪.valuation y
def TeichmullerLiftExists : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∃ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l), IsPlaceWithTeichmullerSection p l 𝒪 r₀ θ ∧ IsArchimedeanValuation 𝒪
def pS {Ω : Type} [Field Ω] (A : Multiset Ω) (n : ℕ) : Ω := (A.map (· ^ n)).sum
def un {Ω : Type} [Field Ω] (𝒪 : ValuationSubring Ω) (A : Multiset Ω) : ℕ := (A.filter fun x => 𝒪.valuation x = 1).card
def Lim : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (𝒪 : ValuationSubring Ω) (A B : Multiset Ω), IsArchimedeanValuation 𝒪 → (∀ x ∈ A + B, x ∈ 𝒪) →
  (∀ y : Ω, y ≠ 0 → ∃ (P : Multiset Ω) (n₀ : ℕ), (∀ x ∈ P, x ∈ 𝒪) ∧ un 𝒪 P + un 𝒪 B = un 𝒪 A ∧ ∀ n, n₀ ≤ n → 𝒪.valuation (pS P n + pS B n - pS A n) < 𝒪.valuation y) →
  ∀ β ∈ B, 𝒪.valuation β = 1 → β ∈ A
def ExteriorPowerPolynomialMatrix : Prop := ∀ r a : ℕ, ∃ (r' : ℕ) (M : Matrix (Fin r') (Fin r') (MvPolynomial (Fin r × Fin r) ℤ)), ∀ (R : Type) [Field R],
  let ev := fun B : Matrix (Fin r) (Fin r) R => M.map (MvPolynomial.aeval fun q => B q.1 q.2)
  ev 1 = 1 ∧ (∀ B B', ev (B * B') = ev B * ev B') ∧ ∀ B (α : Fin r → R), B.charpoly = ∏ i, (X - C (α i)) →
    (ev B).charpoly = ∏ I ∈ Finset.univ.powersetCard a, (X - C (∏ i ∈ I, α i))
def ForAllAlgClosedCharP (P : ∀ (p l : ℕ) (k : Type) [Field k], Prop) : Prop := ∀ (p l : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → l.Prime → p ≠ l → PadicSections.V.IsAlgebraicOverFiniteField k → P p l k
def Kb : Prop := ForAllAlgClosedCharP fun p l k _ => ∀ (a : ℕ) (ι : Type) [Fintype ι] (η c : ι → k), 1 ≤ a → l ∣ p ^ a - 1 → (l = 2 → 4 ∣ p ^ a - 1) → (∀ i, c i ^ p ^ a = c i ∧ ∃ e, η i ^ l ^ e = 1) →
  ∑ i, c i * η i = 0 → ∑ i ∈ Finset.univ.filter (fun i => η i ^ p ^ a = η i), c i * η i = 0
def InvertsPowerRootsOfUnity (l : ℕ) {k : Type} [Field k] (c : k ≃+* k) : Prop := ∀ (e : ℕ) (η : k), η ^ l ^ e = 1 → c η = η⁻¹
def Sep : Prop := ForAllAlgClosedCharP fun p l k _ => ∀ a D : ℕ, 1 ≤ a → ∃ b₀, ∀ b, b₀ ≤ b → ∃ n₀, ∀ (n f d M : ℕ) (s s' : k), n₀ ≤ n → ((p : ZMod (l ^ n)) ^ f = 1 ∨ (p : ZMod (l ^ n)) ^ f = -1) →
  1 ≤ d * M → d * M ≤ D → (∀ x ∈ ({s ^ l ^ b, s' ^ l ^ b} : Set k), x ^ p ^ a = x ∧ x ≠ 0 ∧ x ≠ 1) →
  (∀ ζ : k, ζ ^ l ^ b = 1 → ∃ e, (∏ i ∈ Finset.range d, ((1 - s / ζ) / (1 - s' / ζ)) ^ p ^ (f * i)) ^ (M * l ^ e) = 1) →
  ∃ c : k ≃+* k, (PuncturedLineSections.C0 l c ∧ s' = c s) ∨ (InvertsPowerRootsOfUnity l c ∧ s' * c s = 1)
def Fld : Prop := ForAllAlgClosedCharP fun _ l k _ => ∀ S : Set k, 0 ∈ S → (∃ z ∈ S, z ≠ 0 ∧ z ≠ 1) → (∀ x ∈ S, 1 - x ∈ S ∧ ∀ y ∈ S, x * y ∈ S) →
  (∀ (b : ℕ) (r : k), 1 ≤ b → ∀ z ∈ S, ∀ z' ∈ S, z ≠ 0 → z ≠ 1 → (1 + z * (r - 1)) ^ l ^ b - 1 = z' * (r ^ l ^ b - 1) → r ^ l ^ b ∈ S) → S = Set.univ
def Chb : Prop := ForAllAlgClosedCharP fun p _ k _ => ∀ (P Q : k[X]) (r₀ : ℕ), r₀.Prime → IsCoprime P Q → Q.Separable → P.natDegree ≤ Q.natDegree → 1 ≤ Q.natDegree → r₀ ∣ Q.natDegree →
  ∃ a₀, ∀ a, a₀ ≤ a → (∀ i, P.coeff i ^ p ^ a = P.coeff i ∧ Q.coeff i ^ p ^ a = Q.coeff i) → (∀ x, Q.IsRoot x → x ^ p ^ a = x) →
    ∃ r z : k, z ^ p ^ a = z ∧ P.eval r = z * Q.eval r ∧ r ^ p ^ (a * r₀) = r ∧ r ^ p ^ a ≠ r
def StP : Prop := ForAllAlgClosedCharP fun p l k _ => ∃ b f x : ℕ, 1 ≤ f ∧ l ^ b ∣ p ^ f - 1 ∧ 0 < x ∧ 2 * x < l ^ b ∧ ∀ ζ : k, ∃ G : k[X], G ≠ 0 ∧ G.IsRoot (-1 - ζ) ∧ ∀ (n : ℕ) (r : k), 1 ≤ n →
  ζ ^ p ^ (f * n) = ζ → r ^ p ^ (f * n) = r → -∑ᶠ w ∈ {w : k | w ^ p ^ (f * n) = w}, (w ^ (l ^ b - 2 * x) * ((w - 1) * (w - ζ) * (w - r)) ^ x) ^ ((p ^ (f * n) - 1) / l ^ b) =
    G.eval r ^ ((p ^ (f * n) - 1) / (p ^ f - 1))
def IsAdmissibleModulus (l p m n₀ : ℕ) : Prop := 1 ≤ m ∧ ∀ r, r.Prime → r ∣ m → SL2FunctionAction.AuxiliaryPrimeCondition l p r (m.factorization r) n₀
def CoordinateProductModPowers : Prop := ∀ (p l m n₀ : ℕ) [Fact p.Prime], l.Prime → p ≠ l → IsAdmissibleModulus l p m n₀ → ∃ (n f : ℕ) (c : ℕ → ℕ → ℕ) (h h' : (ZMod p)[X]), n₀ ≤ n ∧ 1 ≤ n ∧ f = orderOf (p : ZMod (l ^ n)) ∧
  IsCoprime h h' ∧ h' ≠ 0 ∧ (∏ x ∈ Finset.Ioo 0 (l ^ n), ∏ y ∈ Finset.Ioo 0 (l ^ n), ExponentPolynomial p (l ^ n) f x y ^ c x y) * h' ^ m = X * h ^ m
def SepOf : Prop := Kb → Sep
def ChbOfCoordinateFunctions : Prop := AuxiliaryStatementTwentyEight → Chb
def FldOf : Prop := Kb → Chb → Fld
def CoordinateModPowersImplication : Prop := SL2FunctionAction.LemS → LinearFormDualityZMod → BinomialPolynomialDegrees → AffineCurveCorrespondences.CharacterExponentPairLemma → CoordinateProductModPowers

end TrivialZeroRoots
end G
end PadicSections
