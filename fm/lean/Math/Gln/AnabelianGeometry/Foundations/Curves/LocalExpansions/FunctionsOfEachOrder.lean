import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main
import Gln.AnabelianGeometry.Foundations.Curves.LocalExpansions.OrderOfDivisor
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace RiemannRochFunctionOrders

open FunctionFieldLFunctionRoots

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem riemannRoch_finrank_eq_of_le_deg (hL : B.IsFunField k L) (g : ℕ) (hg : B.IsGenus k L g) (E : B.HDiv k L) (hE : 2 * (g : ℤ) - 1 ≤ B.HDiv.deg E) :
    (Module.finrank k (B.LSp E) : ℤ) = B.HDiv.deg E + 1 - g := by
  obtain ⟨K, hK⟩ := PadicSections.K.riemann_roch_any_char k L hL g hg
  have e0 := hK 0
  have e1 := hK K
  rw [sub_zero] at e0
  rw [sub_self] at e1
  rw [V.CPMove_deg_zero] at e0
  have hdK : B.HDiv.deg K = 2 * (g : ℤ) - 2 := by linarith
  have hz : B.LSp (K - E) = ⊥ := by
    apply riemannRochSpace_eq_bot_of_deg_neg hL
    rw [V.CPMove_deg_sub]; omega
  have := hK E
  rw [hz, finrank_bot] at this
  simpa using this

theorem orders (hL : B.IsFunField k L) (g : ℕ) (hg : B.IsGenus k L g) (z a₀ : B.HPlace k L) (hza : z ≠ a₀)
    (m i : ℕ) (hi : i + 2 * g ≤ m) :
    ∃ f ∈ B.LSp (Finsupp.single a₀ (m : ℤ)), f ≠ 0 ∧ dvF k f z = (i : ℤ) := by
  set E : B.HDiv k L := Finsupp.single a₀ (m : ℤ) - Finsupp.single z (i : ℤ) with hEd
  have hdE : B.HDiv.deg E = (m : ℤ) - i := by
    rw [hEd, V.CPMove_deg_sub, divisor_deg_single₂ hL, divisor_deg_single₂ hL]
  obtain ⟨h, h1, h2⟩ := exists_mem_riemannRochSpace_notMem_sub_single₂ hL E z (g := g) (fun D => (hg.1 D).1) (fun D hD => riemannRoch_finrank_eq_of_le_deg hL g hg D hD) (by rw [hdE]; omega)
  obtain ⟨t, ht, hlt⟩ := valuation_gt_of_notMem_riemannRochSpace_sub_single h1 h2
  have hh0 : h ≠ 0 := by
    rintro rfl; exact h2 (Submodule.zero_mem _)
  have hmono : E ≤ Finsupp.single a₀ (m : ℤ) := by
    intro x
    have : 0 ≤ (Finsupp.single z (i : ℤ)) x := by
      rw [Finsupp.single_apply]; split_ifs <;> omega
    simp only [hEd, Finsupp.coe_sub, Pi.sub_apply]
    linarith
  refine ⟨h, riemannRochSpace_mono₄ hmono h1, hh0, ?_⟩
  have hv := PrincipalDivisorOrder.isDivOf_functionDivisor_of_isAlgClosed hL h hh0 z t ht
  have hin := FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 h1 z t ht
  have hEz : E z = -(i : ℤ) := by simp [hEd, hza]
  rw [hEz, neg_neg] at hin
  rw [hEz] at hlt
  have ht0 : 0 < z.1.valuation t := by
    obtain ⟨x, hx⟩ : ∃ x : L, x ∉ z.1 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact z.2.2 (eq_top_iff.2 fun x _ => hc x)
    have hx0 : x ≠ 0 := by rintro rfl; exact hx z.1.zero_mem
    have h1x : 1 < z.1.valuation x := by
      by_contra hc; exact hx ((z.1.valuation_le_one_iff x).1 (not_lt.1 hc))
    have hxi : z.1.valuation x⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1x
    have hpos : 0 < z.1.valuation x⁻¹ := by
      rw [zero_lt_iff, Ne, Valuation.zero_iff]; exact inv_ne_zero hx0
    exact lt_of_lt_of_le hpos (ht.2 _ hxi)
  rw [hv] at hin hlt
  have a1 := (zpow_le_zpow_iff_right_of_lt_one₀ ht0 ht.1).1 hin
  have a2 := (zpow_lt_zpow_iff_right_of_lt_one₀ ht0 ht.1).1 hlt
  omega

end RiemannRochFunctionOrders
end G
end PadicSections
