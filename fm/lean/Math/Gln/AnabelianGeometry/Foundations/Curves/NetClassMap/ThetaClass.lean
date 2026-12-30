import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorModification.Main
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.OddCharacteristicHypothesis

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem wTh_of_sub_mem_prin {p : ℕ} (hS : IsOddCharFunctionField p k F) {D₁ D₂ : HDiv k F} (h : D₁ - D₂ ∈ Prin k F)
    (h2 : WTh p D₂) : WTh p D₁ := by
  obtain ⟨u, hu, hdu⟩ := h
  have h0 := (exact_form_all_properties_holds p 0 0).1.1 k F hS ((p : ℤ) • D₂) (D₁ - D₂) u hu hdu
  have he : (p : ℤ) • D₂ + (p : ℤ) • (D₁ - D₂) = (p : ℤ) • D₁ := by
    rw [← smul_add]; congr 1; abel
  unfold WTh
  rw [← he]
  exact h0.2 h2

theorem classHasNoGoodReducedPair_of_wTh {p l n : ℕ} (hS : IsOddCharFunctionField p k F) (hpn : p < n) (hl : 2 ≤ l) (D : HDiv k F)
    (h : WTh p D) : ClassHasNoGoodReducedPair p l n (QuotientAddGroup.mk D : Pic k F) := by
  intro D' hD'
  have h1 : D' - D ∈ Prin k F := by
    have h3 := (Prin k F).neg_mem ((QuotientAddGroup.eq).1 hD')
    convert h3 using 1
    abel
  exact (exact_form_all_properties_holds p l n).1.2.2.2.1 k F hS hpn hl D' (wTh_of_sub_mem_prin hS h1 h)

theorem deg_single_one₂ (h1 : ∀ V : HPlace k F, V.deg = 1) (V : HPlace k F) :
    HDiv.deg (Finsupp.single V (1 : ℤ)) = 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp)]
  simp [h1]

theorem deg_sum_single_one₂ (h1 : ∀ V : HPlace k F, V.deg = 1) {N : ℕ} (x : Fin N → HPlace k F) :
    HDiv.deg (∑ j, Finsupp.single (x j) (1 : ℤ)) = N := by
  have e : ∀ D : HDiv k F, HDiv.deg D = degHom k F D := fun _ => rfl
  rw [e, map_sum]
  simp only [← e, deg_single_one₂ h1]
  simp

end G
end PadicSections

end
