import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.FundamentalInequalityLemmas

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem grdDataExFund_of (hI : GaussExtensionsIncomparable) (hC : ValuationRingsChineseRemainder) : GaussFundamentalInequality := by
  intro k₁ L _ _ _ p O z hS ι _ W hinj hG m x hx hind
  classical
  have hfd : FiniteDimensional (IntermediateField.adjoin k₁ {z}) L :=
    KummerReductionSourceData.finiteDimensional_adjoin_of_isSeparable₂ hS.2.2.2.2.1 z hS.2.2.2.2.2.2
  have hinc : ∀ i j, W i ≤ W j → i = j := fun i j h =>
    hinj (hI k₁ L p O z hS _ _ (hG i) (hG j) h)
  have hcardT : Fintype.card (Σ i, Fin (m i)) = ∑ i, m i := by simp [Fintype.card_sigma]
  choose b hbW hbi hbj using fun t : (Σ i, Fin (m i)) => hC L ι W hinc t.1 (x t.1 t.2) (hx t.1 t.2)
  by_contra hlt
  have hnli : ¬ LinearIndependent (IntermediateField.adjoin k₁ {z}) b := by
    intro hli
    have := hli.fintype_card_le_finrank
    omega
  obtain ⟨g, hg0, t₁, ht₁⟩ := Fintype.not_linearIndependent_iff.1 hnli
  have hrep : ∀ t, ∃ r s : k₁[X], aeval z s ≠ 0 ∧ (g t : L) = aeval z r / aeval z s := by
    intro t
    obtain ⟨r, s, h⟩ := (IntermediateField.mem_adjoin_simple_iff k₁ (g t : L)).1 (g t).2
    by_cases hs : aeval z s = 0
    · exact ⟨0, 1, by simp, by rw [h, hs]; simp⟩
    · exact ⟨r, s, hs, h⟩
  choose r s hs hrs using hrep
  set P : (Σ i, Fin (m i)) → k₁[X] := fun t => r t * ∏ u ∈ Finset.univ.erase t, s u with hPdef
  have hsum : ∑ t, aeval z (P t) * b t = 0 := by
    have hg1 : ∑ t, (g t : L) * b t = 0 := by
      simpa [Algebra.smul_def] using hg0
    have : ∑ t, aeval z (P t) * b t = (∏ u, aeval z (s u)) * ∑ t, (g t : L) * b t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun u => aeval z (s u)) (Finset.mem_univ t), hrs t]
      simp only [hPdef, map_mul, map_prod]
      field_simp [hs t]
    rw [this, hg1, mul_zero]
  have hPne : P t₁ ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · rintro h
      apply ht₁
      apply Subtype.ext
      rw [hrs t₁, h]
      simp
    · rw [Finset.prod_ne_zero_iff]
      intro u _ h
      exact hs u (by rw [h]; simp)
  let S : Finset (Σ _ : (Σ i, Fin (m i)), ℕ) := Finset.univ.sigma fun t => (P t).support
  have hSne : S.Nonempty :=
    ⟨⟨t₁, (P t₁).natDegree⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
      natDegree_mem_support_of_nonzero hPne⟩⟩
  obtain ⟨⟨t₀, n₀⟩, h0S, hmax⟩ :=
    S.exists_max_image (fun q => O.valuation ((P q.1).coeff q.2)) hSne
  have hc0 : (P t₀).coeff n₀ ≠ 0 := mem_support_iff.1 (Finset.mem_sigma.1 h0S).2
  have hv0 : O.valuation ((P t₀).coeff n₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  set Q : (Σ i, Fin (m i)) → k₁[X] := fun t => C ((P t₀).coeff n₀)⁻¹ * P t with hQdef
  have hQO : ∀ t n, (Q t).coeff n ∈ O := by
    intro t n
    rw [← O.valuation_le_one_iff]
    simp only [hQdef, coeff_C_mul, map_mul, map_inv₀]
    by_cases h : (P t).coeff n = 0
    · simp [h]
    · have := hmax ⟨t, n⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, mem_support_iff.2 h⟩)
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 hv0), mul_one]
      exact this
  have hQ1 : (Q t₀).coeff n₀ = 1 := by
    simp only [hQdef, coeff_C_mul]
    exact inv_mul_cancel₀ hc0
  have hsumQ : ∑ t, aeval z (Q t) * b t = 0 := by
    simp only [hQdef, map_mul, aeval_C, mul_assoc]
    rw [← Finset.mul_sum, hsum, mul_zero]
  have hs2 : ∑ i, ∑ j, aeval z (Q ⟨i, j⟩) * b ⟨i, j⟩ = 0 := by
    rw [← Fintype.sum_sigma (fun t : (Σ i, Fin (m i)) => aeval z (Q t) * b t)]
    exact hsumQ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀.1)] at hs2
  have hE : ∑ j, aeval z (Q ⟨t₀.1, j⟩) * x t₀.1 j =
      ∑ j, aeval z (Q ⟨t₀.1, j⟩) * (x t₀.1 j - b ⟨t₀.1, j⟩) +
        -(∑ i ∈ Finset.univ.erase t₀.1, ∑ j, aeval z (Q ⟨i, j⟩) * b ⟨i, j⟩) := by
    rw [← eq_neg_of_add_eq_zero_left hs2]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hlt1 : (W t₀.1).valuation (∑ j, aeval z (Q ⟨t₀.1, j⟩) * x t₀.1 j) < 1 := by
    rw [hE]
    refine Valuation.map_add_lt _ ?_ ?_
    · refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
      refine grdDataExFund_mulLt _ _ _ (grdDataExFund_polyMem O z _ (hG _) _ (hQO _)) ?_
      rw [Valuation.map_sub_swap]
      exact hbi ⟨t₀.1, j⟩
    · rw [Valuation.map_neg]
      refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
      refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
      refine grdDataExFund_mulLt _ _ _ (grdDataExFund_polyMem O z _ (hG _) _ (hQO _)) ?_
      exact hbj ⟨i, j⟩ t₀.1 (Ne.symm (Finset.ne_of_mem_erase hi))
  have key := hind t₀.1 (fun j => Q ⟨t₀.1, j⟩) (fun j n => hQO _ n) hlt1 t₀.2 n₀
  have e : (⟨t₀.1, t₀.2⟩ : Σ i, Fin (m i)) = t₀ := rfl
  simp only [e, hQ1, map_one] at key
  exact lt_irrefl _ key

end G
end PadicSections
