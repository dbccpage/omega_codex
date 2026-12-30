import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaCharacteristic.DifferentialKillingSquares

noncomputable section
open Classical

namespace PadicSections.G
open B K

theorem thetaCharacteristicCharTwo_holds : ThetaVarieties.ThetaCharacteristicCharTwo := by
  intro k Fk _ _ _ g hk hc hF hg
  have := hk
  have := hc
  have : PerfectRing k 2 := inferInstance
  obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := V.CBaseT_base k Fk hF
  have hb : FunctionFieldBasicFacts k Fk := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨D₁, ω₀, hω₀, hω₀0⟩ := existsNonzeroWeilDifferential_holds k Fk hb g hg
  obtain ⟨W, hW⟩ := weilDifferentialHasDivisor_holds k Fk hb g hg ω₀ D₁ hω₀ hω₀0
  obtain ⟨-, hWd⟩ := riemannRoch_weilDifferential hb hg hω₀0 hW
  have := h4
  obtain ⟨v₀⟩ : Nonempty (HPlace k Fk) := inferInstance
  obtain ⟨f, hf0, hfa⟩ := exists_smul_weilDifferential_sq_eq_zero hF hb hg ((hW W).2 le_rfl) hWd v₀
  have hω0 : RepartitionDualSmul f ω₀ ≠ 0 := fun h =>
    hω₀0 ((functional_action_module k Fk f f 0 ω₀ ω₀).2.2.2.2.2.2 hf0 h)
  obtain ⟨Df, hDf⟩ := h2 f hf0
  have hfL : f ∈ LSp (-Df) := by
    apply Submodule.subset_span
    intro V t ht
    rw [hDf V t ht, Finsupp.neg_apply, neg_neg]
  have hωm : RepartitionDualSmul f ω₀ ∈ WeilDifferentialsOfDivisor (W - -Df) := weilDifferential_smul_mem k Fk W (-Df) f ω₀ hfL ((hW W).2 le_rfl)
  obtain ⟨W', hW'⟩ := weilDifferentialHasDivisor_holds k Fk hb g hg (RepartitionDualSmul f ω₀) _ hωm hω0
  have hev := even_divisor_of_weilDifferential_sq_eq_zero hb hW' hfa
  obtain ⟨hK', hW'd⟩ := riemannRoch_weilDifferential hb hg hω0 hW'
  let κ₀ : HDiv k Fk := Finsupp.mapRange (fun n : ℤ => n / 2) (by simp) W'
  have h2κ : 2 • κ₀ = W' := by
    ext V
    simp only [κ₀, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    push_cast
    exact Int.mul_ediv_cancel' (even_iff_two_dvd.1 (hev V))
  refine ⟨κ₀, ?_, ?_⟩
  · have hd : HDiv.deg (2 • κ₀) = 2 * HDiv.deg κ₀ := by
      rw [two_nsmul, RiemannRochInterpolation.deg_add]; ring
    rw [h2κ, hW'd] at hd
    linarith
  · refine ThetaVarieties.finrank_two_smul_eq_genus_of_isDivOf hb.2.2.1 hW'd hK' one_ne_zero ?_
    rw [h2κ, sub_self]
    intro V t _
    simp

end PadicSections.G
