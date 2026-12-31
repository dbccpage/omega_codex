import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem j0PolA_formIn_zero (E : HDiv k F) : FormIn E (0 : KaehlerDifferential k F) := by
  intro V t _
  exact ⟨0, by simp, by simp⟩

theorem j0PolA_formIn_add (E : HDiv k F) {ω₁ ω₂ : KaehlerDifferential k F}
    (h₁ : FormIn E ω₁) (h₂ : FormIn E ω₂) : FormIn E (ω₁ + ω₂) := by
  intro V t ht
  obtain ⟨a, ha, hva⟩ := h₁ V t ht
  obtain ⟨b, hb, hvb⟩ := h₂ V t ht
  refine ⟨a + b, by rw [ha, hb, add_smul], ?_⟩
  exact (V.1.valuation.map_add a b).trans (max_le hva hvb)

theorem j0PolA_formIn_smul (E : HDiv k F) (c : k) {ω : KaehlerDifferential k F}
    (h : FormIn E ω) : FormIn E (c • ω) := by
  intro V t ht
  obtain ⟨a, ha, hva⟩ := h V t ht
  refine ⟨algebraMap k F c * a, ?_, ?_⟩
  · rw [ha, ← smul_assoc, Algebra.smul_def]
  · have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    rw [map_mul]
    exact (mul_le_of_le_one_left' hc).trans hva

theorem j0PolA_mem_iff (E : HDiv k F) (ω : KaehlerDifferential k F) :
    ω ∈ BoundedPoleForms k F E ↔ FormIn E ω := by
  constructor
  · intro hω
    induction hω using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact j0PolA_formIn_zero E
    | add x y _ _ hx hy => exact j0PolA_formIn_add E hx hy
    | smul c x _ hx => exact j0PolA_formIn_smul E c hx
  · intro hω
    exact Submodule.subset_span hω

end G
end PadicSections
