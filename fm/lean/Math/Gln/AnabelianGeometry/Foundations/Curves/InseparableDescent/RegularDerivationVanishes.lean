import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.DualDerivations
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.PurelyInseparableBase
import Gln.AnabelianGeometry.Foundations.Curves.Models.GeneratedSubring
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch

noncomputable section

open Classical

namespace PadicSections.G.RegularDerivationVanishes

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.SubfieldTranscendenceDegree

theorem core {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C₀ : Cv K Ω)
    (hFF : B.IsFunField Ω C₀.F) (Δ : CoordinateDerivation₂ C₀)
    (hu : ∀ (δ δ' : C₀.F → C₀.F), IsDerivationLiftToFunctions C₀ ⊥ (fun _ => 0) δ → IsDerivationLiftToFunctions C₀ ⊥ (fun _ => 0) δ' →
      ∀ f ∈ C₀.FunctionSubfieldOver ⊥, δ' f - δ f = (δ' Δ.t₀ - δ Δ.t₀) * Δ.dr f)
    (hGn1 : ∀ V : C₀.CurvePlace₂, ∃ t ∈ C₀.F₀, t ∈ V.1 ∧ B.IsUnif V (t - algebraMap Ω C₀.F (C₀.vl V t)))
    (hdeg : B.HDiv.deg (-Δ.K₀) < 0) (hFL : C₀.FunctionSubfieldOver ⊥ = C₀.F₀)
    (δ : C₀.F → C₀.F) (hδ : DerOn C₀.F₀ δ)
    (hδL : ∀ a ∈ (⊥ : IntermediateField K Ω), δ (algebraMap Ω C₀.F a) = 0)
    (hreg : ∀ V : C₀.CurvePlace₂, ∀ f ∈ C₀.F₀, f ∈ V.1 → δ f ∈ V.1) :
    ∀ f ∈ C₀.F₀, δ f = 0 := by
  have hLfδ : IsDerivationLiftToFunctions C₀ ⊥ (fun _ => 0) δ := by
    refine ⟨by rw [hFL]; exact hδ, fun a ha => ?_⟩
    rw [map_zero]
    exact hδL a ha
  have hLf0 : IsDerivationLiftToFunctions C₀ ⊥ (fun _ => 0) (fun _ => 0) := by
    refine ⟨by intro a _ b _; simp, fun a _ => by simp⟩
  have hδeq : ∀ f ∈ C₀.F₀, δ f = δ Δ.t₀ * Δ.dr f := by
    intro f hf
    have := hu (fun _ => 0) δ hLf0 hLfδ f (by rw [hFL]; exact hf)
    simpa using this
  have hIn : B.InL (-Δ.K₀) (δ Δ.t₀) := by
    intro V t' ht'
    obtain ⟨t, ht, htV, hτ⟩ := hGn1 V
    set τ := t - algebraMap Ω C₀.F (C₀.vl V t) with hτdef
    have hdr : Δ.dr τ = Δ.dr t := by
      rw [hτdef, map_sub, Derivation.map_algebraMap, sub_zero]
    have hK := Δ.hK V τ hτ
    have hmem : δ Δ.t₀ * Δ.dr t ∈ V.1 := by rw [← hδeq t ht]; exact hreg V t ht htV
    have hv : V.1.valuation (δ Δ.t₀) * V.1.valuation τ ^ (-Δ.K₀ V) ≤ 1 := by
      rw [← hK, hdr, ← map_mul]
      exact (V.1.valuation_le_one_iff _).2 hmem
    have heq : V.1.valuation t' = V.1.valuation τ := le_antisymm (hτ.2 _ ht'.1) (ht'.2 _ hτ.1)
    have hne : V.1.valuation τ ≠ 0 := PlaceValueUniformizer.unif_ne C₀ V τ hτ
    rw [heq, Finsupp.neg_apply, neg_neg]
    calc V.1.valuation (δ Δ.t₀)
        = V.1.valuation (δ Δ.t₀) * V.1.valuation τ ^ (-Δ.K₀ V) * V.1.valuation τ ^ (Δ.K₀ V) := by
          rw [mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, mul_one]
      _ ≤ 1 * V.1.valuation τ ^ (Δ.K₀ V) := mul_le_mul_left hv _
      _ = V.1.valuation τ ^ (Δ.K₀ V) := one_mul _
  have h0 : δ Δ.t₀ = 0 := RiemannRochInterpolation.eq_zero_of_inL_of_deg_neg₂ hFF hdeg hIn
  intro f hf
  rw [hδeq f hf, h0, zero_mul]

end PadicSections.G.RegularDerivationVanishes
