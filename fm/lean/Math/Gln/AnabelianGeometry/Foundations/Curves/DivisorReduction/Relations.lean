import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Uniformizers
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem eq_zero_of_effective_of_deg_eq_zero₃ {K L : Type} [Field K] [Field L] [Algebra K L] {B : HDiv K L}
    (hd : ∀ W : HPlace K L, W.deg = 1) (h : ∀ W, 0 ≤ B W) (hdeg : HDiv.deg B = 0) : B = 0 := by
  unfold HDiv.deg at hdeg
  simp only [hd, Nat.cast_one, mul_one] at hdeg
  unfold Finsupp.sum at hdeg
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun W _ => h W)).1 hdeg
  ext W
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hW : W ∈ B.support
  · exact hz W hW
  · simpa using hW
theorem principalReducesToPrincipal_holds (_hND : NoDefect₂) (h2 : M2) (h4 : M4) (hCn : ModelConstantsStatement) : PrincipalReducesToPrincipal := by
  intro l _ Ω κ F _ _ _ _ b M D hDG hDP i
  obtain ⟨f, hf0, hfD⟩ := hDP
  have hbase := part_uniformizer_divisor_degree_facts M
  have huF := gaussModel_exists_isUnif M
  choose cs hcs using fun j => LtL_holds M j f hf0
  have hcs0 : ∀ j, cs j ≠ 0 := fun j h => by
    have h' := hcs j
    rw [h, map_zero, zero_mul, map_zero] at h'
    exact zero_ne_one h'
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ (fun j => b.O.valuation (cs j)) ⟨i, Finset.mem_univ _⟩
  have haV : ∀ j, algebraMap Ω F (cs i0) * f ∈ M.V j := by
    intro j
    have hq : cs i0 / cs j ∈ b.O := by
      rw [← b.O.valuation_le_one_iff, map_div₀]
      have hv0 : b.O.valuation (cs j) ≠ 0 := (Valuation.ne_zero_iff _).2 (hcs0 j)
      rw [div_le_one₀ (zero_lt_iff.2 hv0)]
      exact hi0 j (Finset.mem_univ _)
    have e : algebraMap Ω F (cs i0) * f = algebraMap Ω F (cs i0 / cs j) * (algebraMap Ω F (cs j) * f) := by
      rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (hcs0 j)]
    rw [e]
    exact (M.V j).mul_mem _ _ (LtL_D1_PtA.const_mem.2 hq) (((M.V j).valuation_le_one_iff _).1 (hcs j).le)
  set a := algebraMap Ω F (cs i0) * f with ha_def
  obtain ⟨c', hc'i, hc'o⟩ : ∃ c' : Fin M.n → Ω, (∀ j, M.red j a ≠ 0 → c' j = cs i0) ∧
      (∀ j, ¬ M.red j a ≠ 0 → c' j = cs j) :=
    ⟨fun j => if M.red j a ≠ 0 then cs i0 else cs j, fun j hj => if_pos hj, fun j hj => if_neg hj⟩
  have hc'ne : ∀ j, M.red j (algebraMap Ω F (c' j) * f) ≠ 0 := by
    intro j
    by_cases hj : M.red j a ≠ 0
    · rw [hc'i j hj]; exact hj
    · rw [hc'o j hj]; exact LtL_D1_PtA.red_ne_zero_of_val (hcs j)
  choose E' hE' using fun j => (hbase j).2.1 _ (hc'ne j)
  have hEa : ∀ j, M.red j a ≠ 0 → IsDivOf κ (M.Fb j) (M.red j a) (E' j) := by
    intro j hj
    have h' := hE' j
    rw [hc'i j hj] at h'
    exact h'
  have hcn : ∀ j (W : HPlace κ (M.Fb j)), M.Gd ⟨j, W⟩ → E' j W = DivisorReductionHom M D j W := by
    intro j W hg
    rw [divisorReductionHom_apply_of_good h2 M D hg, hCn l Ω κ F b M f D c' E' ⟨j, W⟩ ⟨hf0, hfD⟩ (fun j => ⟨hc'ne j, hE' j⟩)]
    rw [Finset.sum_eq_single j]
    rotate_left
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun W' _ => if_neg fun h => hi' (congrArg Sigma.fst (hg.1 ⟨i', W'⟩ h))
    · intro h; exact absurd (Finset.mem_univ _) h
    rw [finsupp_sum_ite_eq_apply (E' j) W _ (fun W' => ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.1 (hg.1 _ h)).2,
      fun h => by rw [h]; exact (h2 l Ω κ F b M).1.refl _⟩)]
  have hbadQ : ∀ w : M.SpecialFibrePlace, ¬ M.Gd w → ∀ Q, M.PlaceReducesTo₂ Q w → a ∈ Q.1 := by
    intro w hw Q hQ
    have hDQ := goodDifferenceDivisor_apply_eq_zero_of_over_bad h2 M hDG hw hQ
    obtain ⟨t, ht⟩ := huF Q
    have hfQ : f ∈ Q.1 := (divisor_order_criteria_of_isUnif ht hfD).1.2 hDQ.symm.le
    exact Q.1.mul_mem _ _ (Q.2.1 _) hfQ
  have hM2 : ∀ w : M.SpecialFibrePlace, ¬ M.Gd w → ∃ c0, ∀ w', M.SameChartValues w w' → Val w'.2 (M.red w'.1 a) c0 := by
    intro w hw
    obtain ⟨c0, hc0, -⟩ := ((h2 l Ω κ F b M).2.2 w).2.2 a (hbadQ w hw) (fun w' _ => haV w'.1)
    exact ⟨c0, hc0⟩
  have hS : ∀ j, M.red j a ≠ 0 → E' j = DivisorReductionHom M D j := by
    intro j hj
    have hnn : ∀ W, 0 ≤ (E' j - DivisorReductionHom M D j) W := by
      intro W
      by_cases hg : M.Gd ⟨j, W⟩
      · rw [Finsupp.sub_apply, hcn j W hg, sub_self]
      · rw [Finsupp.sub_apply, divisorReductionHom_apply_of_not_good M D hg, sub_zero]
        obtain ⟨c0, hc0⟩ := hM2 ⟨j, W⟩ hg
        have hv : Val W (M.red j a) c0 := hc0 ⟨j, W⟩ ((h2 l Ω κ F b M).1.refl _)
        obtain ⟨t, ht⟩ := (hbase j).1 W
        exact (divisor_order_criteria_of_isUnif ht (hEa j hj)).1.1 ((W.1.valuation_le_one_iff _).1 (ResidueValueDivisor.valuation_le_one_of_isVal hv))
    have hdeg : HDiv.deg (E' j - DivisorReductionHom M D j) = 0 := by
      rw [divisor_deg_sub₄, (hbase j).2.2.2 _ ⟨M.red j a, hj, hEa j hj⟩,
        deg_divisorReductionHom_eq_zero h2 M (fun i => (hbase i).2.2.1) hDG j, sub_zero]
    exact sub_eq_zero.1 (eq_zero_of_effective_of_deg_eq_zero₃ (hbase j).2.2.1 hnn hdeg)
  have hclosed : ∀ w w' : M.SpecialFibrePlace, M.SameChartValues w w' → w.1 ∈ {j | M.red j a ≠ 0} → w'.1 ∈ {j | M.red j a ≠ 0} := by
    rintro ⟨j, W⟩ w' hs hw
    by_cases hg : M.Gd ⟨j, W⟩
    · rw [hg.1 w' hs]; exact hw
    · obtain ⟨c0, hc0⟩ := hM2 ⟨j, W⟩ hg
      have hw' : M.red j a ≠ 0 := hw
      have hE0 : E' j W = 0 := by rw [hS j hw', divisorReductionHom_apply_of_not_good M D hg]
      obtain ⟨t, ht⟩ := (hbase j).1 W
      have hv1 : W.1.valuation (M.red j a) = 1 := by rw [hEa j hw' W t ht, hE0, zpow_zero]
      have hyp375 : c0 ≠ 0 := by
        rintro rfl
        have h0 := ResidueValueDivisor.isVal_zero_iff_valuation_lt_one.1 (hc0 ⟨j, W⟩ ((h2 l Ω κ F b M).1.refl _))
        rw [hv1] at h0; exact lt_irrefl _ h0
      obtain ⟨j', W'⟩ := w'
      show M.red j' a ≠ 0
      intro h0
      have hv : Val W' (M.red j' a) c0 := hc0 ⟨j', W'⟩ hs
      have hk := ResidueValueDivisor.isVal_algebraMap W' (0 : κ)
      rw [map_zero, ← h0] at hk
      exact hyp375 ((ResidueValueDivisor.resV_eq_of_isVal hv).symm.trans (ResidueValueDivisor.resV_eq_of_isVal hk))
  have hi0S : M.red i0 a ≠ 0 := LtL_D1_PtA.red_ne_zero_of_val (hcs i0)
  rcases h4 l Ω κ F b M {j | M.red j a ≠ 0} hclosed with he | hu
  · have hm : i0 ∈ {j | M.red j a ≠ 0} := hi0S
    rw [he] at hm; exact absurd hm (Set.notMem_empty _)
  · have hm : i ∈ {j | M.red j a ≠ 0} := by rw [hu]; trivial
    have hi : M.red i a ≠ 0 := hm
    rw [← hS i hi]; exact ⟨M.red i a, hi, hEa i hi⟩
end PadicSections.G.LocalCurveModels
