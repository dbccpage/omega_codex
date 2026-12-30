import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationReduction.SpecializationStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem specialization_to_zero {Ω : Type} [Field Ω] (s : Sp Ω) : s.SpecializesTo₂ 0 0 :=
  ⟨s.w.zero_mem, by
    have : (⟨0, s.w.zero_mem⟩ : s.w) = 0 := rfl
    rw [this, map_zero]⟩

theorem specialization_to_add {Ω : Type} [Field Ω] (s : Sp Ω) {a b a' b' : Ω} (h : s.SpecializesTo₂ a b)
    (h' : s.SpecializesTo₂ a' b') : s.SpecializesTo₂ (a + a') (b + b') := by
  obtain ⟨ha, hb⟩ := h
  obtain ⟨ha', hb'⟩ := h'
  refine ⟨s.w.add_mem _ _ ha ha', ?_⟩
  have : (⟨a + a', s.w.add_mem _ _ ha ha'⟩ : s.w) = ⟨a, ha⟩ + ⟨a', ha'⟩ := rfl
  rw [this, map_add, hb, hb']

theorem specialization_to_sum {Ω ι : Type} [Field Ω] (s : Sp Ω) (S : Finset ι) (a b : ι → Ω)
    (h : ∀ y ∈ S, s.SpecializesTo₂ (a y) (b y)) : s.SpecializesTo₂ (∑ y ∈ S, a y) (∑ y ∈ S, b y) := by
  induction S using Finset.induction_on with
  | empty => simpa using specialization_to_zero s
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact specialization_to_add s (h i (Finset.mem_insert_self i S))
      (ih (fun y hy => h y (Finset.mem_insert_of_mem hy)))

end PadicSections.G.Mv
