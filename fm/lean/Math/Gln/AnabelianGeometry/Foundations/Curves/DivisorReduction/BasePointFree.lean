import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.ConstantFunctions
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]

theorem place_deg_eq_one_of_isFunField (hF : B.IsFunField Ω F) (V : B.HPlace Ω F) : V.deg = 1 :=
  (PadicSections.V.CBaseT_base Ω F hF).2.2.2.2.2.1 V

theorem divisor_deg_single_of_isFunField (hF : B.IsFunField Ω F) (V : B.HPlace Ω F) (m : ℤ) :
    B.HDiv.deg (Finsupp.single V m : B.HDiv Ω F) = m := by
  rw [PadicSections.G.RiemannRochInterpolation.deg_single, place_deg_eq_one_of_isFunField hF V]; simp

theorem riemannRochSpace_mono_of_isFunField (hF : B.IsFunField Ω F) {D D' : B.HDiv Ω F} (h : D' ≤ D) :
    B.LSp D' ≤ B.LSp D := by
  intro f hf
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃] at hf ⊢
  intro V t ht
  refine le_trans (hf V t ht) ?_
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  exact zpow_le_zpow_right_of_le_one₀ h0 ht.1.le (by have := h V; omega)

theorem finrank_riemannRochSpace_of_deg_gt (hF : B.IsFunField Ω F) {g : ℕ} (hg : B.IsGenus Ω F g) {D : B.HDiv Ω F}
    (hD : 2 * (g : ℤ) - 2 < B.HDiv.deg D) :
    (Module.finrank Ω (B.LSp D) : ℤ) = B.HDiv.deg D + 1 - g :=
  PadicSections.G.RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg hD

theorem exists_mem_riemannRochSpace_notMem_sub_single (hF : B.IsFunField Ω F) {g : ℕ} (hg : B.IsGenus Ω F g) {D : B.HDiv Ω F}
    (V : B.HPlace Ω F) (hD : 2 * (g : ℤ) - 1 < B.HDiv.deg D) :
    ∃ f ∈ B.LSp D, f ∉ B.LSp (D - Finsupp.single V 1) := by
  by_contra hall
  push_neg at hall
  have hle : B.LSp D ≤ B.LSp (D - Finsupp.single V 1) := hall
  have hD' : 2 * (g : ℤ) - 2 < B.HDiv.deg (D - Finsupp.single V 1) := by
    rw [PadicSections.G.RiemannRochInterpolation.deg_sub, divisor_deg_single_of_isFunField hF]; omega
  have h1 := finrank_riemannRochSpace_of_deg_gt hF hg (D := D) (by omega)
  have h2 := finrank_riemannRochSpace_of_deg_gt hF hg hD'
  rw [PadicSections.G.RiemannRochInterpolation.deg_sub, divisor_deg_single_of_isFunField hF] at h2
  haveI : FiniteDimensional Ω (B.LSp (D - Finsupp.single V 1)) := (hg.1 _).1
  have h3 := Submodule.finrank_mono hle
  omega

end PadicSections.G.ThetaVarieties
