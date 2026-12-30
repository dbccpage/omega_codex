import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.AlgebraicStatements
import Gln.AnabelianGeometry.Foundations.LFunctions.ModEllCongruence.RootValuationStatement

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open Polynomial KummerReductionSourceData HE

def ExSet {K : Type} [Field K] (X : Src K) (n : ℕ) : Set (Fin 3 → ZMod (qq X ^ n - 1)) :=
  {a | a = 0 ∨ ∀ v ∈ X.S, ∃ y : K, v.valuation (ba X n a) = v.valuation y ^ (qq X ^ n - 1)}

def Over (P : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], Src K → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∀ (K'' : IntermediateField K' (Cl K')) (X : Src K''), SrcAx p X → KummerClassPullback th j K'' X →
      P p K'' X

def ExceptionalSetUniformlyBounded : Prop :=
  Over fun _ _ _ _ X => ∃ b₀ : ℕ, ∀ n : ℕ, 1 ≤ n → (ExSet X n).ncard ≤ b₀

def LineLPolynomialDegreeLeTwo : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (c : k), c ≠ 0 → c ≠ 1 →
    ∀ (om : TeichmullerMapData k p) (n : ℕ), 1 ≤ n → ∀ a : Fin 3 → ZMod (Nat.card k ^ n - 1), a ≠ 0 →
      ∃ LV : (PadicAlgCl p)[X], LV.natDegree ≤ 2 ∧
        Belongs (K := RatFunc k) k om (FourPuncturePlaces k c) (Nat.card k ^ n) (fz k c fun w => (a w).val) LV

def SourceMonomialIsSUnit : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] (X : Src K), SrcAx p X → ∀ (n : ℕ) (a : Fin 3 → ZMod (qq X ^ n - 1)),
    ba X n a ≠ 0 ∧ ∀ v ∈ PlacesOverSubfield (K := K) X.k, v ∉ X.S → v.valuation (ba X n a) = 1

def TeichmullerImageOfFiniteField {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (om : TeichmullerMapData k p) (Q : ℕ) :
    Set (PadicAlgCl p) := om.om '' {x | x ^ Q = x}

def TeichmullerRingFiniteIntegral : Prop :=
  ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] (om : TeichmullerMapData k p) (Q : ℕ), 2 ≤ Q →
    (TeichmullerImageOfFiniteField om Q).Finite ∧ ∀ g ∈ TeichmullerImageOfFiniteField om Q, IsIntegral ℤ g

def SourceLPolynomialDegreeBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ S : Set (ValuationSubring K), S.Finite → S.Nonempty →
      S ⊆ PlacesOverSubfield (K := K) k → ∃ r : ℕ, ∀ (om : TeichmullerMapData k p) (n : ℕ), 1 ≤ n →
        ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ S → v.valuation b = 1) →
          (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card k ^ n - 1)) →
          ∃ L : (PadicAlgCl p)[X], L.natDegree ≤ r ∧ Belongs (K := K) k om S (Nat.card k ^ n) b L

def LPolynomialComparisonModPrime : Prop :=
  Over fun p _ K _ X => ∀ (om : TeichmullerMapData X.k p) (n : ℕ), 1 ≤ n → ∀ a, a ∉ ExSet X n →
    ∀ LV LU : (PadicAlgCl p)[X],
      Belongs (K := RatFunc X.k) X.k om (FourPuncturePlaces X.k X.c) (qq X ^ n) (fz X.k X.c fun w => (a w).val) LV →
      Belongs (K := K) X.k om X.S (qq X ^ n) (ba X n a) LU →
      ∃ (CV CU : (PadicAlgCl p)[X]) (N s : ℕ)
        (hA : ((LV * CU).coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (TeichmullerImageOfFiniteField om (qq X ^ n)))
        (hB : (((LU * CV * (1 - (Polynomial.C ((qq X ^ n : ℕ) : PadicAlgCl p) * Polynomial.X) ^ N)) ^ s).coeffs :
          Set (PadicAlgCl p)) ⊆ Subring.closure (TeichmullerImageOfFiniteField om (qq X ^ n))),
        1 ≤ N ∧ (∀ z : PadicAlgCl p, CV.eval z = 0 → ‖z‖ = 1) ∧ CU.coeff 0 = 1 ∧
        (LPolynomialDvdAlgebra.DivPrimes (TeichmullerImageOfFiniteField om (qq X ^ n)) _ _ hA hB).Infinite

theorem reductionHypothesisOfKummer_of (h0 : ExceptionalSetUniformlyBounded) (h1 : SourceLPolynomialDegreeBound) (h1v : LineLPolynomialDegreeLeTwo) (hu : SourceMonomialIsSUnit) (hq : TeichmullerRingFiniteIntegral)
    (hm : LPolynomialComparisonModPrime) (hl : LPolynomialDvdAlgebra.DivisibilityLiftingStatement) (hv : ValuationStatement.RootValuationOfPowerDivisibility) : ReductionHypothesisOfKummer := by
  intro p _ F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI K'' X hX hk om
  have hX' := hX
  obtain ⟨hfin, hch, hfun, hc0, hc1, hSf, hSn, hSP, -⟩ := hX'
  haveI := hfin
  haveI := hch
  obtain ⟨b₀, hb₀⟩ := h0 p F c hc ka K' hK th j hI K'' X hX hk
  obtain ⟨r, hr⟩ := h1 p X.k K'' hfun X.S hSf hSn hSP
  refine ⟨r, b₀, fun n hn => ?_⟩
  have hq2 : 2 ≤ qq X := by
    have := Finite.one_lt_card (α := X.k); exact this
  have hQ2 : 2 ≤ qq X ^ n := le_trans hq2 (Nat.le_self_pow (by omega) _)
  haveI : NeZero (qq X ^ n - 1) := ⟨by omega⟩
  refine ⟨(Set.toFinite (ExSet X n)).toFinset, ?_, fun a ha => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; exact hb₀ n hn
  have haE : a ∉ ExSet X n := by simpa using ha
  have ha0 : a ≠ 0 := fun h => haE (Or.inl h)
  have hram : ∃ v ∈ X.S, ¬ ∃ y : K'', v.valuation (ba X n a) = v.valuation y ^ (qq X ^ n - 1) := by
    by_contra hc'
    push_neg at hc'
    exact haE (Or.inr hc')
  obtain ⟨LV, hLV, hBV⟩ := h1v p X.k X.c hc0 hc1 om n hn a ha0
  obtain ⟨hb0, hbS⟩ := hu p K'' X hX n a
  obtain ⟨LU, hLU, hBU⟩ := hr om n hn (ba X n a) hb0 hbS hram
  refine ⟨LV, LU, hLV, hBV, hLU, hBU, fun al h1 h2 hroot => ?_⟩
  obtain ⟨CV, CU, N, s, hA, hB, hN, hCV, hCU, hinf⟩ :=
    hm p F c hc ka K' hK th j hI K'' X hX hk om n hn a haE LV LU hBV hBU
  obtain ⟨hGf, hGi⟩ := hq X.k p om (qq X ^ n) hQ2
  have h00 : (LV * CU).coeff 0 = 1 := by
    rw [Polynomial.mul_coeff_zero, hBV.2.1, hCU, one_mul]
  have hdiv := hl p _ hGf hGi _ _ hA hB h00 hinf
  exact hv p (qq X ^ n) N s LV LU CV hN hCV (dvd_trans (dvd_mul_right LV CU) hdiv) al h1 h2 hroot

end SUnitExceptionalSet
end G
end PadicSections
