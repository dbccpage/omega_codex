import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.LocalStep
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.MinkowskiIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

lemma parseval {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → X → ℂ) (he : ∀ a, Measurable (e a)) (Mb : ℝ)
    (hMb : ∀ a x, ‖e a x‖ ≤ Mb) (hon : ∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0)
    (β : ι → ℂ) : ∫ x, ‖∑ a, β a * e a x‖ ^ 2 ∂μ = ∑ a, ‖β a‖ ^ 2 := by
  have hi : ∀ a b, Integrable (fun x => β a * conj (β b) * (e a x * conj (e b x))) μ := fun a b => by
    refine Integrable.of_bound (((he a).mul ((Complex.continuous_conj.measurable).comp (he b))).const_mul _).aestronglyMeasurable
      (‖β a * conj (β b)‖ * (Mb * Mb)) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hMb a x) (hMb b x) (norm_nonneg _) ((norm_nonneg _).trans (hMb a x))
  have key : ((∫ x, ‖∑ a, β a * e a x‖ ^ 2 ∂μ : ℝ) : ℂ) = ((∑ a, ‖β a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have e1 : ∀ x, ((‖∑ a, β a * e a x‖ ^ 2 : ℝ) : ℂ) =
        ∑ a, ∑ b, β a * conj (β b) * (e a x * conj (e b x)) := fun x => by
      push_cast
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]; ring
    simp only [e1]
    rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ => hi a b]
    have e2 : ∀ a, ∫ x, ∑ b, β a * conj (β b) * (e a x * conj (e b x)) ∂μ = β a * conj (β a) := fun a => by
      rw [integral_finset_sum _ fun b _ => hi a b]
      simp only [integral_const_mul, hon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [e2]
    push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.mul_conj']
  exact_mod_cast key

lemma local_coef (d : ℕ) (e : Fin d → X → ℂ) (j : Fin d → ℕ) (he : ∀ a, Measurable (e a)) (Mb : ℝ)
    (hMb : ∀ a x, ‖e a x‖ ≤ Mb) (hon : ∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0)
    (hsum : ∀ k x, ∑ a ∈ Finset.univ.filter (j · = k), ‖e a x‖ ^ 2 = (Finset.univ.filter (j · = k)).card)
    (hconst : ∀ a, j a = 0 → ∀ x y, e a x = e a y) (hmean : ∀ a, j a ≠ 0 → ∫ x, e a x ∂μ = 0)
    (r : ℝ) (hr : 0 ≤ r) (L : ℕ) (hL : ∀ a, j a ≤ L) (δ : ℝ)
    (hδ : ∑ k ∈ Finset.Icc 1 L, r ^ k * Real.sqrt ((Finset.univ.filter (j · = k)).card) ≤ δ)
    (β : Fin d → ℂ) :
    ∫ x, ‖∑ a, ((r ^ j a : ℝ) : ℂ) * β a * e a x‖ ^ 4 ∂μ ≤
      (if δ ≤ 1 / 2 then 1 else (1 + 4 * δ ^ 2) ^ 2) * (∑ a, ‖β a‖ ^ 2) ^ 2 := by
  have hne : Nonempty X := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := measure_univ (μ := μ)
    rw [Set.univ_eq_empty_iff.2 hn, measure_empty] at this
    exact zero_ne_one this
  obtain ⟨x₀⟩ := hne
  have hδ0 : 0 ≤ δ := le_trans (Finset.sum_nonneg fun k _ => by positivity) hδ
  set S1 := Finset.univ.filter fun a => j a ≠ 0
  set S0 := Finset.univ.filter fun a => j a = 0
  set c : ℂ := ∑ a ∈ S0, β a * e a x₀
  let β' : Fin d → ℂ := fun a => if j a = 0 then 0 else β a
  let h : X → ℂ := fun x => ∑ a, β' a * e a x
  let h' : X → ℂ := fun x => ∑ a ∈ S1, ((r ^ j a : ℝ) : ℂ) * β a * e a x
  have hsplit : ∀ (F : Fin d → ℂ), ∑ a, F a = ∑ a ∈ S0, F a + ∑ a ∈ S1, F a := fun F =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hS0 : ∀ a ∈ S0, j a = 0 := fun a ha => (Finset.mem_filter.1 ha).2
  have hS1 : ∀ a ∈ S1, j a ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  have hh : ∀ x, h x = ∑ a ∈ S1, β a * e a x := fun x => by
    show ∑ a, β' a * e a x = _
    rw [hsplit, Finset.sum_eq_zero (fun a ha => by simp [β', hS0 a ha]), zero_add]
    exact Finset.sum_congr rfl fun a ha => by simp [β', hS1 a ha]
  have hc : ∀ x, ∑ a ∈ S0, β a * e a x = c := fun x =>
    Finset.sum_congr rfl fun a ha => by rw [hconst a (hS0 a ha) x x₀]
  have hF : ∀ x, ∑ a, ((r ^ j a : ℝ) : ℂ) * β a * e a x = c + h' x := fun x => by
    rw [hsplit, ← hc x]
    congr 1
    exact Finset.sum_congr rfl fun a ha => by rw [hS0 a ha]; simp
  have hG : ∀ x, ∑ a, β a * e a x = c + h x := fun x => by
    rw [hsplit, hc x, hh x]
  have hmeas : ∀ (F : Fin d → ℂ) (s : Finset (Fin d)), Measurable fun x => ∑ a ∈ s, F a * e a x :=
    fun F s => Finset.measurable_sum _ fun a _ => measurable_const.mul (he a)
  have hbd : ∀ (F : Fin d → ℂ) (s : Finset (Fin d)) x, ‖∑ a ∈ s, F a * e a x‖ ≤ ∑ a ∈ s, ‖F a‖ * Mb :=
    fun F s x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hMb a x) (norm_nonneg _))
  have hint : ∀ a, Integrable (e a) μ := fun a =>
    Integrable.of_bound (he a).aestronglyMeasurable Mb (Filter.Eventually.of_forall (hMb a))
  have h0 : ∫ x, h x ∂μ = 0 := by
    show ∫ x, ∑ a, β' a * e a x ∂μ = 0
    rw [integral_finset_sum _ fun a _ => (hint a).const_mul _]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [integral_const_mul]
    by_cases hj : j a = 0
    · simp [β', hj]
    · rw [hmean a hj, mul_zero]
  have h0' : ∫ x, h' x ∂μ = 0 := by
    show ∫ x, ∑ a ∈ S1, ((r ^ j a : ℝ) : ℂ) * β a * e a x ∂μ = 0
    rw [integral_finset_sum _ fun a _ => (hint a).const_mul _]
    exact Finset.sum_eq_zero fun a ha => by rw [integral_const_mul, hmean a (hS1 a ha), mul_zero]
  have hpar := parseval μ e he Mb hMb hon β
  have hpar' := parseval μ e he Mb hMb hon β'
  have hsup : ∀ x, ‖h' x‖ ≤ δ * Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) := by
    intro x
    rw [show (∫ x, ‖h x‖ ^ 2 ∂μ) = ∑ a, ‖β' a‖ ^ 2 from hpar']
    set B := ∑ a, ‖β' a‖ ^ 2
    have hB : ∀ k ≥ 1, ∑ a ∈ Finset.univ.filter (j · = k), ‖β a‖ ^ 2 ≤ B := fun k hk => by
      calc ∑ a ∈ Finset.univ.filter (j · = k), ‖β a‖ ^ 2 = ∑ a ∈ Finset.univ.filter (j · = k), ‖β' a‖ ^ 2 :=
            Finset.sum_congr rfl fun a ha => by
              have : j a ≠ 0 := by rw [(Finset.mem_filter.1 ha).2]; omega
              simp [β', this]
        _ ≤ B := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have exists_place_above₆ : h' x = ∑ k ∈ Finset.Icc 1 L, ((r ^ k : ℝ) : ℂ) * ∑ a ∈ Finset.univ.filter (j · = k), β a * e a x := by
      show ∑ a ∈ S1, ((r ^ j a : ℝ) : ℂ) * β a * e a x = _
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 L) (g := j)
        (fun a ha => Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (hS1 a ha), hL a⟩)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mul_sum]
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      have : (S1.filter fun a => j a = k) = Finset.univ.filter (j · = k) := by
        ext a; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨by omega, h⟩
      rw [this]
      exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]; ring
    rw [exists_place_above₆]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.Icc 1 L, ‖((r ^ k : ℝ) : ℂ) * ∑ a ∈ Finset.univ.filter (j · = k), β a * e a x‖
        ≤ ∑ k ∈ Finset.Icc 1 L, r ^ k * Real.sqrt ((Finset.univ.filter (j · = k)).card) * Real.sqrt B := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          calc ‖∑ a ∈ Finset.univ.filter (j · = k), β a * e a x‖
              ≤ ∑ a ∈ Finset.univ.filter (j · = k), ‖β a‖ * ‖e a x‖ :=
                (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => norm_mul _ _))
            _ ≤ Real.sqrt (∑ a ∈ Finset.univ.filter (j · = k), ‖β a‖ ^ 2) *
                Real.sqrt (∑ a ∈ Finset.univ.filter (j · = k), ‖e a x‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
            _ ≤ Real.sqrt B * Real.sqrt ((Finset.univ.filter (j · = k)).card) := by
                rw [hsum k x]
                exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hB k hk1)) (Real.sqrt_nonneg _)
            _ = _ := mul_comm _ _
      _ = (∑ k ∈ Finset.Icc 1 L, r ^ k * Real.sqrt ((Finset.univ.filter (j · = k)).card)) * Real.sqrt B := by
          rw [Finset.sum_mul]
      _ ≤ δ * Real.sqrt B := mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _)
  have hhm : AEStronglyMeasurable h μ := (hmeas β' Finset.univ).aestronglyMeasurable
  have hhm' : AEStronglyMeasurable h' μ := by
    have : Measurable h' := Finset.measurable_sum _ fun a _ => measurable_const.mul (he a)
    exact this.aestronglyMeasurable
  have e1 : ∫ x, ‖∑ a, ((r ^ j a : ℝ) : ℂ) * β a * e a x‖ ^ 4 ∂μ = ∫ x, ‖c + h' x‖ ^ 4 ∂μ := by
    congr 1; funext x; rw [hF x]
  have e2 : ∫ x, ‖c + h x‖ ^ 2 ∂μ = ∑ a, ‖β a‖ ^ 2 := by
    rw [← hpar]; congr 1; funext x; rw [hG x]
  rw [e1]
  by_cases hδh : δ ≤ 1 / 2
  · have hstep := local_step_half μ c h h' (∑ a, ‖β' a‖ * Mb) δ hhm (hbd β' Finset.univ) h0 hhm' h0' hδ0 hδh hsup
    rw [e2] at hstep; rw [if_pos hδh, one_mul]; exact hstep
  · have hstep := local_step μ c h h' (∑ a, ‖β' a‖ * Mb) δ hhm (hbd β' Finset.univ) h0 hhm' h0' hδ0 hsup
    rw [e2] at hstep; rw [if_neg hδh]; exact hstep
end ArtinGaloisProofs.FourthMomentBound
