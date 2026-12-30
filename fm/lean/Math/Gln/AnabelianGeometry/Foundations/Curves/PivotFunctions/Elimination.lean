import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.EchelonForm
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.FinitelyManyGaps
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace PivotWitnessSmallCoeffs
theorem sub_le {l : ℕ} [Fact l.Prime] (x y : ℂ_[l]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  have := (ul_padicComplex l).1
  have h := IsUltrametricDist.norm_add_le_max x (-y)
  rwa [← sub_eq_add_neg, norm_neg] at h
end PivotWitnessSmallCoeffs
theorem pivotWitnessSmallCoeffs_isAwayFromConstantTerms (h0 : L0) : PivotWitnessSmallCoeffs := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X
  have := (ul_padicComplex l).1
  suffices H : ∀ m, ∀ p ∈ PivotSet X, PolarIndexOrder p = m → ∃ a, IsRegularOffDiscs X a ∧ (∀ j n, ‖X.e a j n‖ ≤ 1) ∧
      ‖po (X.e a) p‖ = 1 ∧ (∀ p', PolarIndexOrder p < PolarIndexOrder p' → ‖po (X.e a) p'‖ < 1) ∧
      ∀ q ∈ PivotSet X, q ≠ p → ‖po (X.e a) q‖ < 1 from fun p hp => H _ p hp rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro p hp hm
  obtain ⟨g, gA, g1, gp, gky⟩ := hp
  have IH' : ∀ q : PolarIndex r, ∃ f : F, (q ∈ PivotSet X ∧ PolarIndexOrder q < m) → (IsRegularOffDiscs X f ∧ (∀ j n, ‖X.e f j n‖ ≤ 1) ∧
      ‖po (X.e f) q‖ = 1 ∧ (∀ p', PolarIndexOrder q < PolarIndexOrder p' → ‖po (X.e f) p'‖ < 1) ∧
      ∀ q' ∈ PivotSet X, q' ≠ q → ‖po (X.e f) q'‖ < 1) := by
    intro q
    by_cases hq : q ∈ PivotSet X ∧ PolarIndexOrder q < m
    · obtain ⟨f, hf⟩ := IH _ hq.2 q hq.1 rfl
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose fq hfq using IH'
  choose c1 hc1 using exists_const_eq_polar_coeff X g
  choose c2 hc2 using fun q => exists_const_eq_polar_coeff X (fq q) q
  let Q : Finset (PolarIndex r) := (Finset.univ ×ˢ Finset.range (p.2 + 1)).filter (fun q => q ∈ PivotSet X ∧ PolarIndexOrder q < m)
  have hQ : ∀ q ∈ Q, q ∈ PivotSet X ∧ PolarIndexOrder q < m := fun q hq => (Finset.mem_filter.1 hq).2
  let c : PolarIndex r → Ω := fun q => c1 q / c2 q
  have hc : ∀ q ∈ Q, b.j (c q) * po (X.e (fq q)) q = po (X.e g) q := by
    intro q hq
    have hne : po (X.e (fq q)) q ≠ 0 := by
      intro hz
      have h1 := (hfq q (hQ q hq)).2.2.1
      rw [hz, norm_zero] at h1
      exact zero_ne_one h1
    simp only [c, map_div₀, hc1, hc2]
    field_simp
  have hcn : ∀ q ∈ Q, ‖b.j (c q)‖ ≤ 1 := by
    intro q hq
    have e1 : ‖b.j (c q)‖ * ‖po (X.e (fq q)) q‖ = ‖po (X.e g) q‖ := by rw [← norm_mul, hc q hq]
    rw [(hfq q (hQ q hq)).2.2.1, mul_one] at e1
    rw [e1]; exact g1 _ _
  have hlin : ∀ j n, X.e (g - ∑ q ∈ Q, algebraMap Ω F (c q) * fq q) j n =
      X.e g j n - ∑ q ∈ Q, b.j (c q) * X.e (fq q) j n := by
    intro j n
    rw [echelonSpanning_sub h0, echelonSpanning_sum h0]
    simp only [Pi.sub_apply, Finset.sum_apply, echelonSpanning_smul h0]
  have hpo : ∀ q', po (X.e (g - ∑ q ∈ Q, algebraMap Ω F (c q) * fq q)) q' =
      po (X.e g) q' - ∑ q ∈ Q, b.j (c q) * po (X.e (fq q)) q' := fun q' => polar_coeff_sub_sum h0 X g Q c fq q'
  have sumlt : ∀ s ⊆ Q, ∀ q', (∀ q ∈ s, ‖po (X.e (fq q)) q'‖ < 1) →
      ‖∑ q ∈ s, b.j (c q) * po (X.e (fq q)) q'‖ < 1 := by
    intro s hs q' h
    rcases s.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty, norm_zero]; exact one_pos
    · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun q => b.j (c q) * po (X.e (fq q)) q')
      refine lt_of_le_of_lt hle ?_
      rw [norm_mul]
      calc ‖b.j (c i)‖ * ‖po (X.e (fq i)) q'‖ ≤ 1 * ‖po (X.e (fq i)) q'‖ := by
            gcongr; exact hcn i (hs hi)
        _ < 1 := by rw [one_mul]; exact h i hi
  refine ⟨g - ∑ q ∈ Q, algebraMap Ω F (c q) * fq q, ?_, ?_, ?_, ?_, ?_⟩
  · exact isRegularOffDiscs_sub X gA (isRegularOffDiscs_sum X _ _ fun q hq => isRegularOffDiscs_smul X _ (hfq q (hQ q hq)).1)
  · intro j n
    rw [hlin]
    have hs : ‖∑ q ∈ Q, b.j (c q) * X.e (fq q) j n‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun q hq => by
        rw [norm_mul]; exact mul_le_one₀ (hcn q hq) (norm_nonneg _) ((hfq q (hQ q hq)).2.1 j n)
    exact (PivotWitnessSmallCoeffs.sub_le _ _).trans (max_le (g1 j n) hs)
  · rw [hpo]
    have hS := sumlt Q subset_rfl p fun q hq => (hfq q (hQ q hq)).2.2.2.1 p (by rw [hm]; exact (hQ q hq).2)
    refine (FinitenessOfGaps.norm_eq_of_sub _ _ ?_).trans gp
    rw [sub_sub_cancel_left, norm_neg, gp]; exact hS
  · intro p' hp'
    rw [hpo]
    have hS := sumlt Q subset_rfl p' fun q hq =>
      (hfq q (hQ q hq)).2.2.2.1 p' (lt_trans (by rw [hm]; exact (hQ q hq).2) hp')
    exact lt_of_le_of_lt (PivotWitnessSmallCoeffs.sub_le _ _) (max_lt (gky p' hp') hS)
  · intro q' hq' hne
    rw [hpo]
    rcases lt_trichotomy (PolarIndexOrder q') m with hlt | heq | hgt
    · have hmem : q' ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (Nat.lt_succ_of_le (snd_le_of_polarIndexOrder_lt (hm ▸ hlt)))⟩, hq', hlt⟩
      rw [← Finset.add_sum_erase Q _ hmem, hc q' hmem, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
      refine sumlt _ (Finset.erase_subset _ _) q' fun q hq => ?_
      have hqQ := Finset.mem_of_mem_erase hq
      exact (hfq q (hQ q hqQ)).2.2.2.2 q' hq' (Finset.ne_of_mem_erase hq).symm
    · exact absurd (polarIndexOrder_injective (heq.trans hm.symm)) hne
    · have hS := sumlt Q subset_rfl q' fun q hq => (hfq q (hQ q hq)).2.2.2.1 q' (lt_trans (hQ q hq).2 hgt)
      exact lt_of_le_of_lt (PivotWitnessSmallCoeffs.sub_le _ _) (max_lt (gky q' (by rw [hm]; exact hgt)) hS)
end PadicSections.G.LocalCurveModels
