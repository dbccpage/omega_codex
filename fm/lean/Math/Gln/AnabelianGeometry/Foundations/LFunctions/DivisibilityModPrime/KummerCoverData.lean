import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.CharpolyStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

def OneData (kk K : Type) [Field kk] [Field K] [Algebra kk K] (Q : ℕ) (b : K)
    (L1 : Type) [Field L1] [Algebra (AlgebraicClosure kk) L1] (ι : K →+* L1) (y : L1)
    (s : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1) : Prop :=
  B.IsFunField (AlgebraicClosure kk) L1 ∧
  (∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a)) ∧
  y ^ (Q - 1) = ι b ∧ Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤ ∧
  (∀ x : K, s.σ (ι x) = ι x) ∧
  ∀ a : AlgebraicClosure kk, s.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ Q

section One

variable {kk K L1 : Type} [Field kk] [Field K] [Field L1] [Algebra (AlgebraicClosure kk) L1]

def IsGeometricAut (ι : K →+* L1) (g : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1) : Prop :=
  (∀ x : K, g.σ (ι x) = ι x) ∧ ∀ a : AlgebraicClosure kk, g.σ (algebraMap _ L1 a) = algebraMap _ L1 a

open Classical in
def chL (y : L1) (g : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1) : AlgebraicClosure kk :=
  if h : ∃ a : AlgebraicClosure kk, algebraMap _ L1 a * y = g.σ y then Classical.choose h else 0

variable {p : ℕ} [Fact p.Prime]

def Jch (hd : B.PlaceDegreeAutInvariant.{0}) (om : TeichmullerMapData kk p) {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (ι : K →+* L1) (y : L1) :
    Set (B.Pic0Tors (AlgebraicClosure kk) L1 l) :=
  {x | ∀ g, IsGeometricAut ι g → B.Pic0Tors.push hd g l x = (ioT io (om.om (chL y g))).val • x}

def PhJ (hd : B.PlaceDegreeAutInvariant.{0}) (om : TeichmullerMapData kk p) {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (y : L1) (s : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1)
    (x : B.Pic0Tors (AlgebraicClosure kk) L1 l) : B.Pic0Tors (AlgebraicClosure kk) L1 l :=
  ((Q : ZMod l) * ioT io (om.om (chL y s))).val • B.Pic0Tors.push hd s.inv l x

end One

def LPolynomialDeterminantFormulaModPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk K : Type) [Field kk] [Finite kk] [CharP kk p] [Field K] [Algebra kk K],
    B.IsFunField kk K → ∀ S : Set (ValuationSubring K), S.Finite → S.Nonempty →
      S ⊆ PlacesOverSubfield (K := K) kk → ∀ (om : TeichmullerMapData kk p) (n : ℕ), 1 ≤ n →
        ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) kk, v ∉ S → v.valuation b = 1) →
          (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card kk ^ n - 1)) →
          ∀ L : (PadicAlgCl p)[X], Belongs (K := K) kk om S (Nat.card kk ^ n) b L →
          ∀ hL : (L.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)),
          ∀ (L1 : Type) [Field L1] [Algebra (AlgebraicClosure kk) L1] (ι : K →+* L1) (y : L1)
            (s : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1), OneData kk K (Nat.card kk ^ n) b L1 ι y s →
          ∀ hd : B.PlaceDegreeAutInvariant.{0},
          ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ∣ N → ∃ l₀ : ℕ, ∀ l : ℕ, l.Prime → l₀ ≤ l →
            l ≡ 1 [MOD (Nat.card kk ^ n - 1)] →
            ∀ (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) →+* ZMod l),
            ∀ (M : Type) [AddCommGroup M] [Module (ZMod l) M]
              (e : M →+ B.Pic0Tors (AlgebraicClosure kk) L1 l), Function.Injective e →
              Set.range e = Jch hd om io ι y → ∀ T : Module.End (ZMod l) M,
              (∀ x, e (T x) = PhJ hd om io y s (e x)) →
              (∀ x, T x = 0 → x = 0) ∧ ∃ (d₀ : ℕ) (bs : Module.Basis (Fin d₀) (ZMod l) M)
                (E : (ZMod l)[X]), ioP io L hL = (LinearMap.toMatrix bs bs T).charpolyRev * E ∧
                E.reverse ∣ (X ^ N - 1) ^ L.natDegree

def KummerDescription : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk K : Type) [Field kk] [Finite kk] [CharP kk p] [Field K] [Algebra kk K],
    B.IsFunField kk K → ∀ S : Set (ValuationSubring K), S.Finite → S.Nonempty →
      S ⊆ PlacesOverSubfield (K := K) kk → ∀ (om : TeichmullerMapData kk p) (n : ℕ), 1 ≤ n →
        ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) kk, v ∉ S → v.valuation b = 1) →
          (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card kk ^ n - 1)) →
          ∀ L : (PadicAlgCl p)[X], Belongs (K := K) kk om S (Nat.card kk ^ n) b L →
          ∀ hL : (L.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)),
          ∀ (Om : Type) [Field Om] [Algebra K Om] (ep : Om → AlgebraicClosure kk) (y : Om)
            (ga : Om ≃ₐ[K] Om), CompatibleKummerGaloisData p kk K Om (Nat.card kk ^ n) b ep y ga →
          ∃ (L1 : Type) (_ : Field L1) (_ : Algebra (AlgebraicClosure kk) L1) (ι : K →+* L1) (y' : L1)
            (s : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1), OneData kk K (Nat.card kk ^ n) b L1 ι y' s ∧
          ∀ hd : B.PlaceDegreeAutInvariant.{0}, ∃ l₀ : ℕ, ∀ l : ℕ, l.Prime → l₀ ≤ l →
            l ≡ 1 [MOD (Nat.card kk ^ n - 1)] →
            ∀ (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) →+* ZMod l),
            ∃ (M0 : Submodule (ZMod l) ((Om ≃ₐ[K] Om) → ZMod l))
              (h0 : ∀ x ∈ M0, TwistedConjugationOperator om io ep y ga x ∈ M0),
              (M0 : Set ((Om ≃ₐ[K] Om) → ZMod l)) = ContinuousModLCharacterSet om io ep y ∅ ∧
              ∃ e : M0 →+ B.Pic0Tors (AlgebraicClosure kk) L1 l, Function.Injective e ∧
                Set.range e = Jch hd om io ι y' ∧
                ∀ x, e ((TwistedConjugationOperator om io ep y ga).restrict h0 x) = PhJ hd om io y' s (e x)

def FrobeniusPowerResidueInclusion : Prop :=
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
            ∃ MS : Submodule (ZMod l) ((Om ≃ₐ[K] Om) → ZMod l),
              (MS : Set ((Om ≃ₐ[K] Om) → ZMod l)) = ContinuousModLCharacterSet om io ep y S ∧
              ∀ x ∈ MS, Polynomial.aeval (TwistedConjugationOperator om io ep y ga)
                (X ^ N - Polynomial.C ((Nat.card kk ^ n : ℕ) : ZMod l) ^ N) x ∈ ContinuousModLCharacterSet om io ep y ∅

theorem sideGal_of (hd : B.PlaceDegreeAutInvariant.{0}) (hk : KummerDescription) (ho : LPolynomialDeterminantFormulaModPrime) (hr : FrobeniusPowerResidueInclusion) :
    GaloisDatumDeterminantFormula := by
  intro p _ kk K _ _ _ _ _ hK S hSf hSn hSP om n hn b hb hbS hram L hBL hL Om _ _ ep y ga hG
  obtain ⟨L1, _, _, ι, y', s, hOD, hK'⟩ :=
    hk p kk K hK S hSf hSn hSP om n hn b hb hbS hram L hBL hL Om ep y ga hG
  obtain ⟨lK, hlK⟩ := hK' hd
  obtain ⟨NO, hNO1, hNO⟩ := ho p kk K hK S hSf hSn hSP om n hn b hb hbS hram L hBL hL L1 ι y' s hOD hd
  obtain ⟨NR, hNR1, hNR⟩ := hr p kk K hK S hSf hSn hSP om n hn b hb hbS hram L hBL hL Om ep y ga hG
  refine ⟨NO * NR, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), fun N hN => ?_⟩
  obtain ⟨lO, hlO⟩ := hNO N (dvd_trans (dvd_mul_right _ _) hN)
  obtain ⟨lR, hlR⟩ := hNR N (dvd_trans (dvd_mul_left _ _) hN)
  refine ⟨max lK (max lO lR), fun l hl hll hl1 io => ?_⟩
  obtain ⟨M0, h0, hM0, e, he, hre, hPe⟩ := hlK l hl (by omega) hl1 io
  obtain ⟨MS, hMS, hres⟩ := hlR l hl (by omega) hl1 io
  obtain ⟨hinj, d₀, bs, E, hE, hEd⟩ := hlO l hl (by omega) hl1 io M0 e he hre _ hPe
  refine ⟨M0, MS, h0, hM0, hMS, fun x hx h => ?_, fun x hx => ?_, d₀, bs, E, hE, hEd⟩
  · have := hinj ⟨x, hx⟩ (Subtype.ext h)
    exact congrArg Subtype.val this
  · rw [← SetLike.mem_coe, hM0]; exact hres x hx

end LFunctionModPrime
end G
end PadicSections
