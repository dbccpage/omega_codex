import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Defs
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingFunction.Lemmas

noncomputable section

namespace PadicSections
namespace G

open Polynomial Finset

namespace GrdNineDGauss

variable {k₁ : Type} [Field k₁]

theorem lt_of_not {O : ValuationSubring k₁} {c : k₁} (hc : c ∈ O) (h : O.valuation c ≠ 1) :
    O.valuation c < 1 :=
  lt_of_le_of_ne ((O.valuation_le_one_iff c).2 hc) h

theorem mul_lt {O : ValuationSubring k₁} {a b : k₁} (ha : a ∈ O) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b :=
        mul_le_mul' ((O.valuation_le_one_iff a).2 ha) le_rfl
    _ = O.valuation b := one_mul _
    _ < 1 := hb

theorem sub_lt {O : ValuationSubring k₁} {a b : k₁} (ha : O.valuation a < 1)
    (hb : O.valuation b < 1) : O.valuation (a - b) < 1 :=
  lt_of_le_of_lt (O.valuation.map_sub a b) (max_lt ha hb)

theorem div_in {O : ValuationSubring k₁} {P : k₁[X]} {α : k₁} (hα : α ∈ O)
    (hP : ∀ i, P.coeff i ∈ O) (hPu : ∃ i, O.valuation (P.coeff i) = 1) (hr : IsRoot P α) :
    (∀ i, (P /ₘ (X - C α)).coeff i ∈ O) ∧ ∃ i, O.valuation ((P /ₘ (X - C α)).coeff i) = 1 := by
  set Q := P /ₘ (X - C α) with hQ
  have hQO : ∀ i, Q.coeff i ∈ O := by
    intro i
    rw [hQ, coeff_divByMonic_X_sub_C]
    exact sum_mem (fun j _ => mul_mem (pow_mem hα _) (hP j))
  refine ⟨hQO, ?_⟩
  by_contra hn
  push Not at hn
  have hm : ∀ i, O.valuation (Q.coeff i) < 1 := fun i => lt_of_not (hQO i) (hn i)
  have hPe : P = Q * (X - C α) := by
    rw [mul_comm, hQ, mul_divByMonic_eq_iff_isRoot.2 hr]
  obtain ⟨i, hi⟩ := hPu
  rw [hPe] at hi
  rcases i with _ | i
  · rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg] at hi
    rw [Valuation.map_neg] at hi
    exact absurd hi (ne_of_lt (by rw [mul_comm]; exact mul_lt hα (hm 0)))
  · rw [coeff_mul_X_sub_C] at hi
    exact absurd hi (ne_of_lt (sub_lt (hm i) (by rw [mul_comm]; exact mul_lt hα (hm (i + 1)))))

theorem div_out {O : ValuationSubring k₁} {P : k₁[X]} {α : k₁} (hα : α ∉ O)
    (hP : ∀ i, P.coeff i ∈ O) (hPu : ∃ i, O.valuation (P.coeff i) = 1) (hr : IsRoot P α) :
    P = (1 - C α⁻¹ * X) * (C (-α) * (P /ₘ (X - C α))) ∧
      (∀ i, (C (-α) * (P /ₘ (X - C α))).coeff i ∈ O) ∧
      ∃ i, O.valuation ((C (-α) * (P /ₘ (X - C α))).coeff i) = 1 := by
  have hα0 : α ≠ 0 := by rintro rfl; exact hα O.zero_mem
  have hu : α⁻¹ ∈ O := (O.mem_or_inv_mem α).resolve_left hα
  have hum : O.valuation α⁻¹ < 1 := by
    refine GrdNineDGlue.lt_of_inv_not_mem ?_
    rwa [inv_inv]
  set Q' := C (-α) * (P /ₘ (X - C α)) with hQ'
  have hPe : P = (1 - C α⁻¹ * X) * Q' := by
    have h1 : (X - C α) * (P /ₘ (X - C α)) = P := mul_divByMonic_eq_iff_isRoot.2 hr
    have h2 : (1 - C α⁻¹ * X) * C (-α) = X - C α := by
      rw [sub_mul, one_mul, mul_assoc, mul_comm X, ← mul_assoc, ← C_mul]
      rw [show α⁻¹ * -α = -1 by field_simp]
      simp only [C_neg, C_1]
      ring
    rw [hQ', ← mul_assoc, h2, h1]
  clear_value Q'
  have h0 : P.coeff 0 = Q'.coeff 0 := by
    conv_lhs => rw [hPe]
    simp [sub_mul, mul_assoc]
  have hS : ∀ j, P.coeff (j + 1) = Q'.coeff (j + 1) - α⁻¹ * Q'.coeff j := by
    intro j
    conv_lhs => rw [hPe]
    rw [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul]
  have hQO : ∀ i, Q'.coeff i ∈ O := by
    intro i
    induction i with
    | zero => rw [← h0]; exact hP 0
    | succ j ih =>
      have : Q'.coeff (j + 1) = P.coeff (j + 1) + α⁻¹ * Q'.coeff j := by rw [hS j]; ring
      rw [this]; exact add_mem (hP _) (mul_mem hu ih)
  refine ⟨hPe, hQO, ?_⟩
  by_contra hn
  push Not at hn
  have hm : ∀ i, O.valuation (Q'.coeff i) < 1 := fun i => lt_of_not (hQO i) (hn i)
  obtain ⟨i, hi⟩ := hPu
  rcases i with _ | i
  · rw [h0] at hi; exact absurd hi (ne_of_lt (hm 0))
  · rw [hS i] at hi
    exact absurd hi (ne_of_lt (sub_lt (hm _) (by rw [mul_comm]; exact mul_lt (hQO i) hum)))

end GrdNineDGauss

open GrdNineDGauss in
theorem grdNineDGauss_holds : NonconstantReductionGaussValuation := by
  intro k₁ L _ _ _ hac O W x hWc hxW hxc
  refine ⟨hWc, ?_⟩
  have hmemW : ∀ c ∈ O, algebraMap k₁ L c ∈ W := fun c hc => by
    have : c ∈ W.comap (algebraMap k₁ L) := by rw [hWc]; exact hc
    exact this
  have hunit : ∀ c ∈ O, O.valuation c = 1 → W.valuation (algebraMap k₁ L c) = 1 := by
    intro c hc h1
    have h0 : c ≠ 0 := by rintro rfl; simp at h1
    have hc' : c⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
    refine GrdNineDGlue.val_one (hmemW c hc) ?_ ((_root_.map_ne_zero _).2 h0)
    rw [← map_inv₀]; exact hmemW _ hc'
  suffices H : ∀ n (P : k₁[X]), P.natDegree = n → (∀ i, P.coeff i ∈ O) →
      (∃ i, O.valuation (P.coeff i) = 1) → W.valuation (aeval x P) = 1 from
    fun P hP hPu => H _ P rfl hP hPu
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hP hPu
  have hP0 : P ≠ 0 := by
    rintro rfl; obtain ⟨i, hi⟩ := hPu; simp at hi
  by_cases hn0 : n = 0
  · subst hn0
    rw [eq_C_of_natDegree_eq_zero hn, aeval_C]
    obtain ⟨i, hi⟩ := hPu
    have hi0 : i = 0 := by
      have hne : P.coeff i ≠ 0 := by intro h; rw [h, map_zero] at hi; exact zero_ne_one hi
      have := le_natDegree_of_ne_zero hne
      omega
    subst hi0
    exact hunit _ (hP 0) hi
  · have hdeg : P.degree ≠ 0 := by
      rw [degree_eq_natDegree hP0]
      exact_mod_cast (show P.natDegree ≠ 0 by omega)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg
    have hdq : (P /ₘ (X - C α)).natDegree < n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C α), natDegree_X_sub_C]; omega
    by_cases hαO : α ∈ O
    · obtain ⟨hQ, hQu⟩ := div_in hαO hP hPu hα
      have hPe : P = (X - C α) * (P /ₘ (X - C α)) := (mul_divByMonic_eq_iff_isRoot.2 hα).symm
      rw [hPe, map_mul, map_mul, ih _ hdq _ rfl hQ hQu, mul_one]
      simp only [map_sub, aeval_X, aeval_C]
      exact hxc α hαO
    · obtain ⟨hPe, hQ, hQu⟩ := div_out hαO hP hPu hα
      have hdq' : (C (-α) * (P /ₘ (X - C α))).natDegree < n :=
        lt_of_le_of_lt (natDegree_C_mul_le _ _) hdq
      rw [hPe, map_mul, map_mul, ih _ hdq' _ rfl hQ hQu, mul_one]
      have huW : W.valuation (algebraMap k₁ L α⁻¹) < 1 := by
        refine GrdNineDGlue.lt_of_inv_not_mem ?_
        rw [← map_inv₀, inv_inv]
        intro h
        have h' : α ∈ W.comap (algebraMap k₁ L) := h
        rw [hWc] at h'
        exact hαO h'
      have hux : W.valuation (algebraMap k₁ L α⁻¹ * x) < 1 := by
        rw [map_mul]
        calc W.valuation (algebraMap k₁ L α⁻¹) * W.valuation x
            ≤ W.valuation (algebraMap k₁ L α⁻¹) * 1 :=
              mul_le_mul' le_rfl ((W.valuation_le_one_iff x).2 hxW)
          _ = W.valuation (algebraMap k₁ L α⁻¹) := mul_one _
          _ < 1 := huW
      simp only [map_sub, map_one, map_mul, aeval_X, aeval_C]
      rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one]), map_one]

end G
end PadicSections
