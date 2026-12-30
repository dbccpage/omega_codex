import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.LowCoefficients
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.PowerSeriesFactorization
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.ProductOverPlaces
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.LogarithmicDerivative

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem heckeReciprocalRootsReduction_holds : HeckeReciprocalRootsReduction := by
  intro hHK hGG l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi henv f ch hP hf0
  have hF := henv.1
  have hfp := FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hF
  have hd : ∀ v : B.HPlace ka K, 1 ≤ v.deg := fun v => ((FunctionFieldLFunctionRoots.base_holds ka K hF).2.2.2.2.2.2.1 v).1
  have hEul : EulerProductCoefficientIdentity := eulerProduct_over_places_of_logDeriv eul_holds
  set q : EllAdicAlgClosure l := (Nat.card ka : EllAdicAlgClosure l) with hqdef
  have hq1 : ‖q‖ = 1 := norm_natCard_eq_one_of_ne_char hp hlp ka
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq1; exact zero_ne_one hq1
  set G := GsD ψ om pi K0 ch⁻¹ f with hGdef
  have hG0 : G ≠ 0 := by
    intro h
    have h2 := hGG l p hp hlp ka K g K0 om ψ pi henv f ch hP
    rw [← hGdef, h, mul_zero] at h2
    exact (zpow_ne_zero _ hq0) h2.symm
  set c : ℤ := 2 * g - 2 + f.deg with hcdef
  set a : ℤ → EllAdicAlgClosure l := cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch f.support with hadef
  set a' : ℤ → EllAdicAlgClosure l := cf pi (fun _ => (1 : EllAdicAlgClosure l)) ch⁻¹ f.support with ha'def
  have hHK' : ∀ j : ℤ, a (c - j) = q ^ (g - 1 - j) * G * a' j := fun j =>
    hHK l p hp hlp ka K g K0 om ψ pi henv f ch hP hf0 j
  have hneg : ∀ j : ℤ, j < 0 → a j = 0 := fun j hj => cf_eq_zero_of_neg pi _ ch f.support hj
  have hneg' : ∀ j : ℤ, j < 0 → a' j = 0 := fun j hj => cf_eq_zero_of_neg pi _ ch⁻¹ f.support hj
  have ha0 : a 0 = 1 := cf_one_zero_eq_one hd pi ch f.support
  have ha'0 : a' 0 = 1 := cf_one_zero_eq_one hd pi ch⁻¹ f.support
  have hc0 : 0 ≤ c := by
    by_contra hlt
    rw [not_le] at hlt
    have := hHK' c
    rw [sub_self, ha0, hneg' c hlt, mul_zero] at this
    exact one_ne_zero this
  obtain ⟨cn, hcn⟩ : ∃ cn : ℕ, c = cn := ⟨c.toNat, (Int.toNat_of_nonneg hc0).symm⟩
  have hfac : ∀ j : ℤ, q ^ (g - 1 - j) * G ≠ 0 := fun j => mul_ne_zero (zpow_ne_zero _ hq0) hG0
  have hch1 : ∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1 := hP.1.2.1
  have hch2 : ∃ n : ℕ, 0 < n ∧ ∀ x, ch⁻¹ x ^ n = 1 := by
    obtain ⟨n, hn, h⟩ := hch1
    exact ⟨n, hn, fun x => by rw [MonoidHom.inv_apply, inv_pow, h x, inv_one]⟩
  set κ : EllAdicAlgClosure l := (q ^ (g - 1) * G)⁻¹ with hκ
  have hz : ∀ i : ℕ, cn < i → a i = 0 := by
    intro i hi
    have hlt : c - i < 0 := by rw [hcn]; omega
    have := hHK' (c - i)
    rw [sub_sub_cancel, hneg' (c - i) hlt, mul_zero] at this
    exact this
  have hz' : ∀ i : ℕ, cn < i → a' i = 0 := by
    intro i hi
    have hlt : c - i < 0 := by rw [hcn]; omega
    have := hHK' i
    rw [hneg (c - i) hlt] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (hfac i)
  have hdu : ∀ i : ℕ, i ≤ cn → a' i = κ * q ^ i * a ((cn - i : ℕ) : ℤ) := by
    intro i hi
    have hci : ((cn - i : ℕ) : ℤ) = c - i := by rw [hcn, Nat.cast_sub hi]
    have hz2 : q ^ (g - 1 - (i : ℤ)) = q ^ (g - 1) * (q ^ i)⁻¹ := by
      rw [zpow_sub₀ hq0 (g - 1) (i : ℤ), zpow_natCast, div_eq_mul_inv]
    have hg1 : q ^ (g - 1) ≠ 0 := zpow_ne_zero _ hq0
    rw [hci, hHK' i, hκ, hz2]
    field_simp
  obtain ⟨B, hB, hBn, hPa, hQa, hk⟩ := exists_dual_powerSeries_factorization (a := fun n : ℕ => a n) (a' := fun n : ℕ => a' n)
    (c := cn) (κ := κ) hq1 (by simpa using ha0) (by simpa using ha'0)
    (fun i => norm_cf_one_le_one pi ch hch1 f.support _ (hfp.1 _))
    (fun i => norm_cf_one_le_one pi ch⁻¹ hch2 f.support _ (hfp.1 _)) hz hz' hdu
  have hprod : (B.map fun b => -b).prod = q ^ (g - 1) * G := by
    rw [eq_inv_of_mul_eq_one_right hk, hκ, inv_inv]
  rw [Multiset.prod_map_neg, hB] at hprod
  refine ⟨B, fun m hm => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h := (euler_product_series_mul_prod_eq_prod hEul hF hfp pi f.support ch B 0).2
      (by rw [Multiset.map_zero, Multiset.prod_zero, mul_one]; exact hPa) m hm
    rw [h]; simp [ps]
  · have h := (euler_product_series_mul_prod_eq_prod hEul hF hfp pi f.support ch⁻¹ (B.map fun b => q / b)
      ((0 : Multiset (EllAdicAlgClosure l)).map fun b => q / b)).2
      (by rw [Multiset.map_zero, Multiset.map_zero, Multiset.prod_zero, mul_one]; exact hQa) m hm
    rw [h]; simp [ps]
  · exact hBn
  · rw [hB, hcn]
  · rw [hB, ← hprod, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
