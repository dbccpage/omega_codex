import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.DiscretePlaces.DegreeOneDiscrete

noncomputable section

namespace PadicSections.G.RationalPlaceTable

open PadicSections.B PadicSections.V

theorem exists_uniformizer_of_deg_one {L FL : Type} [Field L] [Field FL] [Algebra L FL] (hfun : IsFunField L FL)
    (P : HPlace L FL) (hP : P.deg = 1) :
    ∃ t : FL, IsUnif P t ∧ ∀ f : FL, f ≠ 0 → ∃ k : ℤ, P.1.valuation f = P.1.valuation t ^ k := by
  obtain ⟨t, ht0, ht1, hfd⟩ := degreeOnePlaceValue_choose hfun P hP
  have hv0 : P.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  let γ : (P.1.ValueGroup)ˣ := Units.mk0 _ hv0
  have hγ : γ < 1 := Units.val_lt_val.1 (by simpa [γ] using ht1)
  have H : ∀ (r : ℕ) (δ : Fin r → (P.1.ValueGroup)ˣ),
      (∀ i j, i ≠ j → δ i / δ j ∉ Subgroup.zpowers γ) →
        r ≤ Module.finrank (IntermediateField.adjoin L ({t} : Set FL)) FL := by
    intro r δ hδ
    choose f hf using fun i => P.1.valuation_surjective (δ i : P.1.ValueGroup)
    have hf0 : ∀ i, f i ≠ 0 := fun i h => (δ i).ne_zero (by rw [← hf i, h, map_zero])
    have hli := degreeOnePlace_indep P ht0 ht1 f hf0 (by
      intro i j hij k heq
      apply hδ i j hij
      refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, ← hf i, ← hf j, heq,
        mul_div_cancel_left₀ _ ((Valuation.ne_zero_iff _).2 (hf0 j))]
      rfl)
    simpa using hli.fintype_card_le_finrank
  obtain ⟨π, hπ1, hπmax, hπgen⟩ := exists_greatest_lt_one_generator γ hγ _ H
  obtain ⟨t0, ht0v⟩ := P.1.valuation_surjective (π : P.1.ValueGroup)
  refine ⟨t0, ⟨?_, fun a ha => ?_⟩, fun f hf => ?_⟩
  · rw [ht0v]
    simpa using Units.val_lt_val.2 hπ1
  · by_cases ha0 : a = 0
    · rw [ha0, map_zero]
      exact zero_le
    · have hne : P.1.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
      have hu : Units.mk0 _ hne < 1 :=
        Units.val_lt_val.1 (by rw [Units.val_mk0, Units.val_one]; exact ha)
      rw [ht0v]
      exact Units.val_le_val.2 (hπmax _ hu)
  · obtain ⟨k, hk⟩ := hπgen (Units.mk0 _ ((Valuation.ne_zero_iff _).2 hf))
    refine ⟨k, ?_⟩
    rw [ht0v, ← Units.val_zpow_eq_zpow_val, ← hk]
    rfl

end PadicSections.G.RationalPlaceTable
