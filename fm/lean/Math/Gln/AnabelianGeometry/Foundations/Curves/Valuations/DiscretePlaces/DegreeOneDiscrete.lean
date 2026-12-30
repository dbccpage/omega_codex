import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.DiscretePlaces.OrderedGroupCosets
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.DiscretePlaces.RationalFunctionValues

noncomputable section

universe u

namespace PadicSections
namespace V

open B

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL]

theorem degreeOnePlace_indep (P : HPlace L FL) {t : FL} (ht0 : t ≠ 0) (ht1 : P.1.valuation t < 1)
    {r : ℕ} (f : Fin r → FL) (hf0 : ∀ i, f i ≠ 0)
    (hcos : ∀ i j, i ≠ j → ∀ k : ℤ,
      P.1.valuation (f i) ≠ P.1.valuation (f j) * P.1.valuation t ^ k) :
    LinearIndependent (IntermediateField.adjoin L ({t} : Set FL)) f := by
  classical
  have hγ0 : P.1.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht0
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  let s' := s.filter (fun j => g j ≠ 0)
  have hs'ne : s'.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨j0, hj0, hmax⟩ := s'.exists_max_image (fun j => P.1.valuation ((g j : FL) * f j)) hs'ne
  have hgv : ∀ j ∈ s', ∃ k : ℤ, P.1.valuation (g j : FL) = P.1.valuation t ^ k := fun j hj =>
    degreeOnePlaceValue_adjoin P ht0 ht1 (g j).2 (fun h => (Finset.mem_filter.1 hj).2 (Subtype.ext h))
  have hdist : ∀ j ∈ s' \ {j0}, P.1.valuation ((g j : FL) * f j) <
      P.1.valuation ((g j0 : FL) * f j0) := by
    intro j hj
    obtain ⟨hjs, hjne⟩ := Finset.mem_sdiff.1 hj
    have hne : j ≠ j0 := fun h => hjne (Finset.mem_singleton.2 h)
    refine lt_of_le_of_ne (hmax j hjs) (fun heq => ?_)
    obtain ⟨a, ha⟩ := hgv j hjs
    obtain ⟨b, hb⟩ := hgv j0 hj0
    apply hcos j0 j (Ne.symm hne) (a - b)
    rw [map_mul, map_mul, ha, hb] at heq
    rw [zpow_sub₀ hγ0, ← mul_div_assoc, eq_div_iff (zpow_ne_zero _ hγ0),
      mul_comm (P.1.valuation (f j0)), mul_comm (P.1.valuation (f j))]
    exact heq.symm
  have hsum' : ∑ j ∈ s', (g j : FL) * f j = 0 := by
    rw [Finset.sum_filter_of_ne]
    · rw [← hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]
      rfl
    · intro j _ hj h0
      apply hj
      rw [h0, ZeroMemClass.coe_zero, zero_mul]
  have hv := Valuation.map_sum_eq_of_lt P.1.valuation hj0 hdist
  rw [hsum', map_zero] at hv
  have hg0 : (g j0 : FL) ≠ 0 := fun h => (Finset.mem_filter.1 hj0).2 (Subtype.ext h)
  exact (Valuation.ne_zero_iff _).2 (mul_ne_zero hg0 (hf0 j0)) hv.symm

theorem degreeOnePlace_disc : DegreeOnePlaceDiscrete.{u} := by
  intro L _ _ FL _ _ hfun P hP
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

end V
end PadicSections
