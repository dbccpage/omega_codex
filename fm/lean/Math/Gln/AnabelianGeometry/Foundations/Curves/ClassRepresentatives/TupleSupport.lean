import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaNetRationality.AlgebraicDescent

noncomputable section
open Classical
namespace PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem ovr_mono₂ (C : Cv K Ω) {L M : IntermediateField K Ω} (h : L ≤ M)
    {U : Submodule Ω C.F} (hU : C.IsSpannedOverSubfield L U) : C.IsSpannedOverSubfield M U := by
  unfold Cv.IsSpannedOverSubfield at hU ⊢
  apply le_antisymm
  · conv_lhs => rw [hU]
    apply Submodule.span_mono
    exact Set.inter_subset_inter_right _ (FL_monotone C h)
  · rw [Submodule.span_le]; exact Set.inter_subset_left

theorem not_pt (C : Cv K Ω) {M : IntermediateField K Ω} {V : C.CurvePlace₂} (hg : C.IsGenericPointOver M V)
    (hpt : C.IsRationalPointOver M V) : False := by
  obtain ⟨⟨t, htM, htu⟩, -⟩ := hpt
  have hle : V.1.valuation t ≤ 1 := le_of_lt htu.1
  have htV : t ∈ V.1 := (V.1.valuation_le_one_iff t).1 hle
  have hnc : t ∉ algebraMap Ω C.F '' (M : Set Ω) := by
    rintro ⟨c, -, rfl⟩
    by_cases hc : c = 0
    · subst hc
      rw [map_zero] at htu
      obtain ⟨x, hx⟩ : ∃ x : C.F, x ∉ V.1 := by
        by_contra hcon
        push Not at hcon
        exact V.2.2 (eq_top_iff.2 fun x _ => hcon x)
      have hx0 : x ≠ 0 := by rintro rfl; exact hx V.1.zero_mem
      have hv : 1 < V.1.valuation x := by
        rw [← not_le]; intro h; exact hx ((V.1.valuation_le_one_iff x).1 h)
      have hvi : V.1.valuation x⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
      have := htu.2 x⁻¹ hvi
      rw [map_zero] at this
      have h0 : V.1.valuation x⁻¹ = 0 := le_antisymm this zero_le
      rw [map_inv₀, inv_eq_zero, map_eq_zero] at h0
      exact hx0 h0
    · have h1 : V.1.valuation (algebraMap Ω C.F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
      have h2 : V.1.valuation (algebraMap Ω C.F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
      rw [map_inv₀, map_inv₀] at h2
      have hne : V.1.valuation (algebraMap Ω C.F c) ≠ 0 := by simp [hc]
      have h3 : V.1.valuation (algebraMap Ω C.F c) = 1 :=
        le_antisymm h1 (by rwa [inv_le_one₀ (zero_lt_iff.2 hne)] at h2)
      exact absurd htu.1 (by rw [h3]; exact lt_irrefl 1)
  apply hg t htM hnc
  refine ⟨htV, 0, M.zero_mem, ?_⟩
  rw [map_zero, sub_zero]; exact htu.1

theorem adjoin_le_adjoin_of_le_sup₃ {L' A B M : IntermediateField K Ω} (hM : M ≤ L') (h : A ≤ B ⊔ M) :
    IntermediateField.adjoin L' (A : Set Ω) ≤ IntermediateField.adjoin L' (B : Set Ω) := by
  rw [IntermediateField.adjoin_le_iff]
  intro x hx
  have hx' : x ∈ B ⊔ M := h hx
  have hle : B ⊔ M ≤ (IntermediateField.adjoin L' (B : Set Ω)).restrictScalars K := by
    apply sup_le
    · intro y hy; exact IntermediateField.subset_adjoin L' _ hy
    · intro y hy; exact (IntermediateField.adjoin L' (B : Set Ω)).algebraMap_mem ⟨y, hM hy⟩
  exact hle hx'

theorem EP_apply_self_of_injective (C : Cv K Ω) (Q : Fin C.g → C.CurvePlace₂) (hQ : Function.Injective Q) (j : Fin C.g) :
    C.PlaceSumDivisor₂ Q (Q j) = 1 := by
  unfold Cv.PlaceSumDivisor₂
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; rw [Finsupp.single_apply, if_neg (fun e => hij (hQ e))]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem EP_apply_eq_zero_of_ne (C : Cv K Ω) (P : Fin C.g → C.CurvePlace₂) (V : C.CurvePlace₂) (hV : ∀ i, P i ≠ V) :
    C.PlaceSumDivisor₂ P V = 0 := by
  unfold Cv.PlaceSumDivisor₂
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [Finsupp.single_apply, if_neg (hV i)]

theorem exists_eq_of_mem_support_EP (C : Cv K Ω) (P : Fin C.g → C.CurvePlace₂) (V : C.CurvePlace₂) (hV : V ∈ (C.PlaceSumDivisor₂ P).support) :
    ∃ i, P i = V := by
  by_contra h
  push Not at h
  exact Finsupp.mem_support_iff.1 hV (EP_apply_eq_zero_of_ne C P V h)

end PadicSections.G.ThetaVarieties
