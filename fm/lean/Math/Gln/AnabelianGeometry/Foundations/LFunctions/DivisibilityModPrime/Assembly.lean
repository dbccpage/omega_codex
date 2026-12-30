import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

theorem mem_lifts_subtype_iff_coeffs_subset {R : Type} [CommRing R] (T : Subring R) (P : R[X]) :
    P ∈ Polynomial.lifts T.subtype ↔ (P.coeffs : Set R) ⊆ T := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  constructor
  · intro h x hx
    obtain ⟨m, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hx
    obtain ⟨y, hy⟩ := h m
    rw [← hy]; exact y.2
  · intro h m
    by_cases hm : P.coeff m = 0
    · exact ⟨0, by simp [hm]⟩
    · exact ⟨⟨_, h (Polynomial.coeff_mem_coeffs hm)⟩, rfl⟩

theorem toSubring_eq_of_map_subtype_eq {R : Type} [CommRing R] (T : Subring R) (P : R[X])
    (hP : (P.coeffs : Set R) ⊆ T) (q : T[X]) (hq : q.map T.subtype = P) : P.toSubring T hP = q :=
  Polynomial.map_injective _ Subtype.val_injective (by rw [Polynomial.map_toSubring, hq])

theorem lPolynomialComparisonModPrime_of (hint : AuxiliaryPrimeStatement₃) (hs : RamifiedSUnitLPolynomialModPrime) (hp : SourceGaloisDataForLargePrimes) (hio : TeichmullerRingMapToPrimeField) (hr : ReversePolynomialDivisibility)
    (ht : TransferStatement₂) (hl : CharacterLPolynomial.ProjectiveLineFourPlaces) (hu : SUnitExceptionalSet.SourceMonomialIsSUnit) : SUnitExceptionalSet.LPolynomialComparisonModPrime := by
  intro p _ F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI K'' X hX hk om n hn a haE LV LU hBV hBU
  obtain ⟨hLV, hLU⟩ := hint p F c hc ka K' hK th j hI K'' X hX hk om n hn a haE LV LU hBV hBU
  have hX' := hX
  obtain ⟨hfin, hch, hfun, hc0, hc1, hSf, hSn, hSP, -⟩ := hX'
  haveI := hfin
  haveI := hch
  have ha0 : a ≠ 0 := fun h => haE (Or.inl h)
  have hram : ∃ v ∈ X.S, ¬ ∃ y : K'', v.valuation (ba X n a) = v.valuation y ^ (qq X ^ n - 1) := by
    by_contra hc'
    push_neg at hc'
    exact haE (Or.inr hc')
  obtain ⟨hb0, hbS⟩ := hu p K'' X hX n a
  obtain ⟨hlK, -, hlSf, hlSn, hlSP, -, hla⟩ := hl p X.k X.c hc0 hc1
  obtain ⟨hf0, hfS, hfr⟩ := hla n hn a
  obtain ⟨epU, yU, gaU, hGU, epF, yF, gaF, hGF, hcF, lP, hlP⟩ :=
    hp p F c hc ka K' hK th j hI K'' X hX hk om n hn a haE LV LU hBV hBU
  obtain ⟨epV, yV, gaV, hGV, htr2⟩ := ht p F X.k c X.c om n (fun w => (a w).val) epF yF gaF hGF hcF
  obtain ⟨NU, hNU1, hNU⟩ :=
    hs p X.k K'' hfun X.S hSf hSn hSP om n hn _ hb0 hbS hram LU hBU hLU (Cl K') epU yU gaU hGU
  obtain ⟨NV, hNV1, hNV⟩ := hs p X.k (RatFunc X.k) hlK _ hlSf hlSn hlSP om n hn _ hf0 hfS (hfr ha0)
    LV hBV hLV (Cl (RatFunc X.k)) epV yV gaV hGV
  obtain ⟨lU, hlU⟩ := hNU (NU * NV) (dvd_mul_right _ _)
  obtain ⟨lV, hlV⟩ := hNV (NU * NV) (dvd_mul_left _ _)
  have hq2 : 2 ≤ qq X := Finite.one_lt_card (α := X.k)
  have hQ2 : 2 ≤ qq X ^ n := le_trans hq2 (Nat.le_self_pow (by omega) _)
  have hN1 : 1 ≤ NU * NV := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hA : ((LV * 1).coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n)) := by
    rw [mul_one]; exact hLV
  have hB : (((LU * (1 - Polynomial.X ^ (NU * NV)) * (1 - (Polynomial.C ((qq X ^ n : ℕ) : PadicAlgCl p) *
      Polynomial.X) ^ (NU * NV))) ^ LV.natDegree).coeffs : Set (PadicAlgCl p)) ⊆
      Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n)) := by
    rw [← mem_lifts_subtype_iff_coeffs_subset, Polynomial.lifts_iff_liftsRing]
    have hU' := (Polynomial.lifts_iff_liftsRing _ _).1 ((mem_lifts_subtype_iff_coeffs_subset _ _).2 hLU)
    have hC : Polynomial.C ((qq X ^ n : ℕ) : PadicAlgCl p) ∈
        Polynomial.liftsRing (Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n))).subtype := by
      rw [← Polynomial.lifts_iff_liftsRing]
      have := Polynomial.C_mem_lifts (Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n))).subtype
        ((qq X ^ n : ℕ) : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n)))
      simpa using this
    have hX1 : (Polynomial.X : (PadicAlgCl p)[X]) ∈
        Polynomial.liftsRing (Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n))).subtype := by
      rw [← Polynomial.lifts_iff_liftsRing]; exact Polynomial.X_mem_lifts _
    exact pow_mem (mul_mem (mul_mem hU' (sub_mem (one_mem _) (pow_mem hX1 _)))
      (sub_mem (one_mem _) (pow_mem (mul_mem hC hX1) _))) _
  refine ⟨1 - Polynomial.X ^ (NU * NV), 1, NU * NV, LV.natDegree, hA, hB, hN1, ?_, by simp, ?_⟩
  · intro z hz
    have h1 : z ^ (NU * NV) = 1 := by
      simp only [eval_sub, eval_one, eval_pow, eval_X] at hz
      exact (sub_eq_zero.1 hz).symm
    have h2 : ‖z‖ ^ (NU * NV) = 1 := by rw [← norm_pow, h1, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).1 h2
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨l, hlp, hlM, hl1⟩ :=
    Nat.exists_prime_gt_modEq_one (k := qq X ^ n - 1) (max M (max lU (max lV lP))) (by omega)
  haveI : Fact l.Prime := ⟨hlp⟩
  obtain ⟨io⟩ := hio X.k p om (qq X ^ n) hQ2 l hlp hl1
  have ha := (hlU l hlp (by omega) hl1 io).1
  have hb := (hlV l hlp (by omega) hl1 io).2 _ (htr2 l io _ (hlP l hlp (by omega) hl1 io _ ha))
  have e0 : ∀ (L : (PadicAlgCl p)[X]) (hL : (L.coeffs : Set (PadicAlgCl p)) ⊆
      Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n))), L.coeff 0 = 1 → (ioP io L hL).coeff 0 = 1 := by
    intro L hL h0
    have e : (L.toSubring _ hL).coeff 0 = 1 := Subtype.ext (by rw [Polynomial.coeff_toSubring]; exact h0)
    simp [ioP, Polynomial.coeff_map, e]
  have hrev := hr (ZMod l) (ioP io LV hLV) (ioP io LU hLU) ((qq X ^ n : ℕ) : ZMod l) (NU * NV)
    LV.natDegree hN1 (e0 LV hLV hBV.2.1) (e0 LU hLU hBU.2.1) hb
  have hlhs : ((LV * 1).toSubring _ hA).map io = ioP io LV hLV := by
    rw [toSubring_eq_of_map_subtype_eq _ _ hA (LV.toSubring _ hLV) (by rw [Polynomial.map_toSubring, mul_one])]
    rfl
  have hrhs : (((LU * (1 - Polynomial.X ^ (NU * NV)) * (1 - (Polynomial.C ((qq X ^ n : ℕ) : PadicAlgCl p) *
      Polynomial.X) ^ (NU * NV))) ^ LV.natDegree).toSubring _ hB).map io =
      (ioP io LU hLU * (1 - Polynomial.X ^ (NU * NV)) * (1 - (Polynomial.C ((qq X ^ n : ℕ) : ZMod l) * Polynomial.X) ^ (NU * NV))) ^
        LV.natDegree := by
    rw [toSubring_eq_of_map_subtype_eq _ _ hB ((LU.toSubring _ hLU * (1 - Polynomial.X ^ (NU * NV)) *
      (1 - (Polynomial.C ((qq X ^ n : ℕ) : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n))) * Polynomial.X) ^ (NU * NV))) ^
        LV.natDegree) (by simp [Polynomial.map_toSubring])]
    simp [ioP]
  have hmem : l ∈ LPolynomialDvdAlgebra.DivPrimes (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (qq X ^ n)) (LV * 1) _ hA hB :=
    ⟨hlp, ZMod l, inferInstance, ZMod.ringChar_zmod_n l, io, by rw [hlhs, hrhs]; exact hrev⟩
  have := hM hmem
  omega

end LFunctionModPrime
end G
end PadicSections
