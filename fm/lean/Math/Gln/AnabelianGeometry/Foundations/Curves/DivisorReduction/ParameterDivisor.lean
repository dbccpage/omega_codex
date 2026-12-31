import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DivisorValuation

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem parameter_divisor_order_bounds (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) {P x y : C.CurvePlace₂}
    (hyP : y ≠ P) {N : ℕ} {τ τ' : C.F} (hτ0 : τ ≠ 0)
    (hτL : τ ∈ B.LSp ((N : ℤ) • Finsupp.single P 1)) (hτx : τ ∈ x.1) (hτv : C.vl x τ = 0)
    (hr1 : τ' ∈ B.LSp ((N : ℤ) • Finsupp.single P 1 - Finsupp.single y 1))
    (hr2 : τ' ∉ B.LSp ((N : ℤ) • Finsupp.single P 1 - Finsupp.single y 1 - Finsupp.single y 1))
    (hc : ∃ c : Ω, τ' - τ = algebraMap Ω C.F c) {Dτ Dτ' : C.Dv}
    (hD : B.IsDivOf Ω C.F τ Dτ) (hD' : B.IsDivOf Ω C.F τ' Dτ') :
    (∀ V, V ≠ P → 0 ≤ Dτ V) ∧ 1 ≤ Dτ x ∧ (∀ V, V ≠ P → 0 ≤ Dτ' V) ∧ Dτ' y = 1 ∧
      Dτ P < 0 ∧ Dτ' P = Dτ P := by
  haveI := hΩ
  have hX : ∀ V, V ≠ P → ((N : ℤ) • Finsupp.single P 1 : C.Dv) V = 0 := fun V hV => by
    simp [Finsupp.single_apply, Ne.symm hV]
  have h1 := (mem_riemannRochSpace_iff_neg_le_div hF hD _).1 hτL
  have hle : ((N : ℤ) • Finsupp.single P 1 - Finsupp.single y 1 : C.Dv) ≤
      (N : ℤ) • Finsupp.single P 1 := by
    intro V
    simp only [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have h1' := (mem_riemannRochSpace_iff_neg_le_div hF hD' _).1 (riemannRochSpace_mono_of_isFunField hF hle hr1)
  have hA : ∀ V, V ≠ P → 0 ≤ Dτ V := fun V hV => by have := h1 V; rw [hX V hV] at this; omega
  have hA' : ∀ V, V ≠ P → 0 ≤ Dτ' V := fun V hV => by have := h1' V; rw [hX V hV] at this; omega
  have hx1 : 1 ≤ Dτ x := by
    have hs := C.valuation_sub_placeValue_lt_one_of_mem hF hΩ x hτx
    rw [hτv, map_zero, sub_zero] at hs
    have := (valuation_lt_one_iff_pos_of_isDivOf hF hD x).1 hs
    omega
  have hy1 : Dτ' y = 1 := by
    have e1 := (mem_riemannRochSpace_iff_neg_le_div hF hD' _).1 hr1 y
    have e2 := (mem_riemannRochSpace_iff_neg_le_div hF hD' _).not.1 hr2
    push_neg at e2
    obtain ⟨V, hV⟩ := e2
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at e1 hV
    rw [if_neg (Ne.symm hyP)] at e1
    by_cases hVy : V = y
    · subst hVy
      rw [if_neg (Ne.symm hyP)] at hV
      simp at e1 hV
      omega
    · have e3 := (mem_riemannRochSpace_iff_neg_le_div hF hD' _).1 hr1 V
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at e3
      rw [if_neg (Ne.symm hVy)] at hV e3
      simp at e1 hV e3
      omega
  have hP0 : Dτ P < 0 := by
    by_contra hge
    push_neg at hge
    have hall : ∀ V, -(0 : C.Dv) V ≤ Dτ V := fun V => by
      by_cases hV : V = P
      · subst hV; simpa using hge
      · simpa using hA V hV
    obtain ⟨c, hc'⟩ := exists_eq_algebraMap_of_mem_riemannRochSpace_zero hF ((mem_riemannRochSpace_iff_neg_le_div hF hD _).2 hall)
    rw [hc', C.placeValue_algebraMap₂ hF hΩ x] at hτv
    rw [hc', hτv, map_zero] at hτ0
    exact hτ0 rfl
  refine ⟨hA, hx1, hA', hy1, hP0, ?_⟩
  obtain ⟨c, hc⟩ := hc
  have hgt := one_lt_valuation_of_isDivOf_neg hF hD P hP0
  have hcv : P.1.valuation (algebraMap Ω C.F c) < P.1.valuation τ :=
    lt_of_le_of_lt ((P.1.valuation_le_one_iff _).2 (P.2.1 c)) hgt
  have hτ' : τ' = τ + algebraMap Ω C.F c := by rw [← hc]; ring
  have hval : P.1.valuation τ' = P.1.valuation τ := by
    rw [hτ', Valuation.map_add_eq_of_lt_left _ hcv]
  exact div_apply_eq_of_valuation_eq hF hD' hD P hval

end Cv

end PadicSections.G.ThetaVarieties
