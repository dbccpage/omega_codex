import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.CongruentProducts
import Gln.AnabelianGeometry.Foundations.LFunctions.SquareCongruence.CoefficientCongruences

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem card_and_prod_of_powerSeries_close {F : Type} [NormedField F] [IsUltrametricDist F] (A Bp Bm : Multiset F)
    (S0 S1 : PowerSeries F) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hA : ∀ a ∈ A, ‖a‖ = 1) (hBp : ∀ b ∈ Bp, ‖b‖ = 1) (hBm : ∀ b ∈ Bm, ‖b‖ = 1)
    (hE0 : S0 = (A.map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod)
    (hE1 : S1 * ((Bm + Bm).map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod =
      ((Bp + Bp).map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod)
    (hS : ∀ n, ‖PowerSeries.coeff n S0 - PowerSeries.coeff n S1‖ ≤ r) :
    A.card + 2 * Bm.card = 2 * Bp.card ∧ ‖A.prod * (Bm.prod * Bm.prod) - Bp.prod * Bp.prod‖ ≤ r := by
  have hR : ∀ n, ‖PowerSeries.coeff n
      ((Bm + Bm).map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod‖ ≤ 1 := by
    intro n
    rw [← coe_prodOneSubMulX_powerSeries, Polynomial.coeff_coe]
    apply norm_coeff_prodOneSubMulX_le_one
    intro b hb
    rw [Multiset.mem_add, or_self] at hb
    exact (hBm b hb).le
  have key := norm_coeff_mul_sub_coeff_mul_le S0 S1 _ r hr0 hS hR
  rw [hE0, hE1] at key
  have hPX : ∀ n, ‖(prodOneSubMulX (A + (Bm + Bm))).coeff n - (prodOneSubMulX (Bp + Bp)).coeff n‖ ≤ r := by
    intro n
    have k := key n
    rw [← Polynomial.coeff_coe, ← Polynomial.coeff_coe, coe_prodOneSubMulX_powerSeries, coe_prodOneSubMulX_powerSeries, Multiset.map_add,
      Multiset.prod_add]
    exact k
  have hnA : ∀ a ∈ A + (Bm + Bm), ‖a‖ = 1 := by
    intro a ha
    rcases Multiset.mem_add.1 ha with h | h
    · exact hA a h
    · rw [Multiset.mem_add, or_self] at h; exact hBm a h
  have hnB : ∀ a ∈ Bp + Bp, ‖a‖ = 1 := by
    intro a ha
    rw [Multiset.mem_add, or_self] at ha; exact hBp a ha
  obtain ⟨hcard, hprod⟩ := card_eq_and_prod_close_of_coeff_close _ _ hnA hnB _ hr1 hPX
  simp only [Multiset.card_add, Multiset.prod_add] at hcard hprod
  exact ⟨by omega, hprod⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
