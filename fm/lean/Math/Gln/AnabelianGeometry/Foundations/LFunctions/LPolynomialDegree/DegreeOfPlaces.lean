import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.ExceptionalSet

noncomputable section

namespace PadicSections
namespace G
namespace CharacterLPolynomial

open Polynomial KummerReductionSourceData HE

def placeSetDegree (k : Type) [Field k] {K : Type} [Field K] [Algebra k K] (S : Set (ValuationSubring K)) : ℕ :=
  ∑ᶠ (P : B.HPlace k K) (_ : P.1 ∈ S), P.deg

def RamifiedSUnitLPolynomialBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ g : ℤ, B.IsGenus k K g → ∀ S : Set (ValuationSubring K), S.Finite →
      S.Nonempty → S ⊆ PlacesOverSubfield (K := K) k → ∀ (om : TeichmullerMapData k p) (n : ℕ), 1 ≤ n →
        ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ S → v.valuation b = 1) →
          (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card k ^ n - 1)) →
          ∃ L : (PadicAlgCl p)[X], (L.natDegree : ℤ) ≤ 2 * g - 2 + placeSetDegree k S ∧
            Belongs (K := K) k om S (Nat.card k ^ n) b L ∧
            (L.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card k ^ n))

def FunctionFieldHasGenus : Prop :=
  ∀ (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K], B.IsFunField k K →
    ∃ g : ℤ, B.IsGenus k K g

def ProjectiveLineFourPlaces : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k] [Finite k] [CharP k p] (c : k), c ≠ 0 → c ≠ 1 →
    B.IsFunField k (RatFunc k) ∧ B.IsGenus k (RatFunc k) 0 ∧ (FourPuncturePlaces k c).Finite ∧ (FourPuncturePlaces k c).Nonempty ∧
    FourPuncturePlaces k c ⊆ PlacesOverSubfield (K := RatFunc k) k ∧ placeSetDegree k (FourPuncturePlaces k c) = 4 ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ a : Fin 3 → ZMod (Nat.card k ^ n - 1),
      fz k c (fun w => (a w).val) ≠ 0 ∧
      (∀ v ∈ PlacesOverSubfield (K := RatFunc k) k, v ∉ FourPuncturePlaces k c → v.valuation (fz k c fun w => (a w).val) = 1) ∧
      (a ≠ 0 → ∃ v ∈ FourPuncturePlaces k c, ¬ ∃ y : RatFunc k,
        v.valuation (fz k c fun w => (a w).val) = v.valuation y ^ (Nat.card k ^ n - 1))

theorem h1_of (hg : RamifiedSUnitLPolynomialBound) (he : FunctionFieldHasGenus) : SUnitExceptionalSet.SourceLPolynomialDegreeBound := by
  intro p _ k K _ _ _ _ _ hK S hSf hSn hSP
  obtain ⟨g, hg'⟩ := he k K hK
  refine ⟨(2 * g - 2 + placeSetDegree k S).toNat, fun om n hn b hb hbS hram => ?_⟩
  obtain ⟨L, hL, hB, -⟩ := hg p k K hK g hg' S hSf hSn hSP om n hn b hb hbS hram
  exact ⟨L, by omega, hB⟩

theorem lineLPolynomialDegreeLeTwo_of (hg : RamifiedSUnitLPolynomialBound) (hl : ProjectiveLineFourPlaces) : SUnitExceptionalSet.LineLPolynomialDegreeLeTwo := by
  intro p _ k _ _ _ c hc0 hc1 om n hn a ha
  obtain ⟨hK, hg0, hSf, hSn, hSP, hd, hu⟩ := hl p k c hc0 hc1
  obtain ⟨h0, hS, hr⟩ := hu n hn a
  obtain ⟨L, hL, hB, -⟩ := hg p k (RatFunc k) hK 0 hg0 (FourPuncturePlaces k c) hSf hSn hSP om n hn _ h0 hS (hr ha)
  refine ⟨L, ?_, hB⟩
  rw [hd] at hL
  omega

end CharacterLPolynomial
end G
end PadicSections
