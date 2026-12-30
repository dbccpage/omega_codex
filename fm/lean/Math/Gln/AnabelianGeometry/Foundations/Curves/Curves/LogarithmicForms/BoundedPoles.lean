import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

namespace PadicSections
namespace K
namespace FormsBoundedPoles

open PadicSections.B PadicSections.O

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem formIn_zero (E : HDiv K F) : FormIn E (0 : KaehlerDifferential K F) := by
  intro V t _
  exact ⟨0, by rw [zero_smul], by rw [map_zero]; exact zero_le⟩

theorem formIn_add {E : HDiv K F} {ω ω' : KaehlerDifferential K F} (h : FormIn E ω)
    (h' : FormIn E ω') : FormIn E (ω + ω') := by
  intro V t ht
  obtain ⟨a, rfl, ha⟩ := h V t ht
  obtain ⟨b, hb, hbv⟩ := h' V t ht
  refine ⟨a + b, by rw [hb, add_smul], ?_⟩
  exact Valuation.map_add_le _ ha hbv

theorem formIn_smul {E : HDiv K F} (c : K) {ω : KaehlerDifferential K F} (h : FormIn E ω) :
    FormIn E (c • ω) := by
  intro V t ht
  obtain ⟨a, rfl, ha⟩ := h V t ht
  refine ⟨algebraMap K F c * a, by rw [← smul_assoc, Algebra.smul_def, mul_smul], ?_⟩
  have hc : V.1.valuation (algebraMap K F c) ≤ 1 :=
    (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  rw [map_mul]
  calc V.1.valuation (algebraMap K F c) * V.1.valuation a ≤ 1 * V.1.valuation a := by
        gcongr
    _ = V.1.valuation a := one_mul _
    _ ≤ _ := ha

theorem mem_H0 (E : HDiv K F) (ω : KaehlerDifferential K F) : ω ∈ BoundedPoleForms K F E ↔ FormIn E ω := by
  refine ⟨fun hω => ?_, fun hω => Submodule.subset_span hω⟩
  induction hω using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact formIn_zero E
  | add x y _ _ hx hy => exact formIn_add hx hy
  | smul a x _ hx => exact formIn_smul a hx

theorem formIn_push (s : ConstantPreservingAut₃ K F) (P : KaehlerDifferential K F →+ KaehlerDifferential K F)
    (hd : ∀ f : F, P (KaehlerDifferential.D K F f) = KaehlerDifferential.D K F (s.σ f))
    (hs : ∀ (f : F) (ω : KaehlerDifferential K F), P (f • ω) = s.σ f • P ω) (E : HDiv K F)
    (ω : KaehlerDifferential K F) (hω : FormIn E ω) : FormIn (HDiv.push s E) (P ω) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  have ht' := IsUnif.of_push s V ht
  obtain ⟨h, rfl, hv⟩ := hω V _ ht'
  refine ⟨s.σ h, ?_, ?_⟩
  · show P (h • dd (k := K) (s.σ.symm t)) = s.σ h • dd (k := K) t
    rw [hs, hd, RingEquiv.apply_symm_apply]
  · rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_le_iff]
    simpa only [RingEquiv.symm_apply_apply, map_zpow₀] using hv

theorem formIn0_push (s : ConstantPreservingAut₃ K F) (P : KaehlerDifferential K F →+ KaehlerDifferential K F)
    (hd : ∀ f : F, P (KaehlerDifferential.D K F f) = KaehlerDifferential.D K F (s.σ f))
    (hs : ∀ (f : F) (ω : KaehlerDifferential K F), P (f • ω) = s.σ f • P ω)
    (ω : KaehlerDifferential K F) (hω : FormIn 0 ω) : FormIn 0 (P ω) := by
  have := formIn_push s P hd hs 0 ω hω
  rwa [map_zero] at this

end FormsBoundedPoles
end K
end PadicSections
