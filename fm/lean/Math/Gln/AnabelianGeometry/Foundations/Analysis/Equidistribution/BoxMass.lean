import Gln.AnabelianGeometry.Foundations.Analysis.Equidistribution.IndexedStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Analysis.Equidistribution.ProductFunctions

noncomputable section
namespace PadicSections
namespace G
namespace BoxIndicatorTrapezoidBounds

open Finset Filter Topology MeasureTheory PadicSections.G.TrapezoidIntegral

lemma prod_lower_le {t : ℕ} (a : Fin t → ℝ) (s δ : ℝ) (hδ : 0 < δ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∀ i, a i + s ≤ 1) (x : Fin t → ℝ) :
    (∏ i, tz (a i + s / 2) (s / 2) δ (x i : UnitAddCircle)) ≤
      if (∀ i, a i ≤ Int.fract (x i) ∧ Int.fract (x i) < a i + s) then 1 else 0 := by
  split_ifs with h
  · exact Finset.prod_le_one₀ (fun i _ => trapezoid_nonneg₂ _ _ _ _) (fun i _ => trapezoid_le_one₂ _ _ _ _)
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have h0 : tz (a i + s / 2) (s / 2) δ (x i : UnitAddCircle) = 0 := by
      rcases (trapezoid_nonneg₂ (a i + s / 2) (s / 2) δ (x i : UnitAddCircle)).lt_or_eq with hlt | heq
      · exact absurd (mem_interval_of_lower_trapezoid_pos hδ (ha i) (hs i) hlt) hi
      · exact heq.symm
    exact (Finset.prod_eq_zero (Finset.mem_univ i) h0).le

lemma le_prod_upper {t : ℕ} (a : Fin t → ℝ) (s δ : ℝ) (hδ : 0 < δ) (x : Fin t → ℝ) :
    (if (∀ i, a i ≤ Int.fract (x i) ∧ Int.fract (x i) < a i + s) then (1 : ℝ) else 0) ≤
      ∏ i, tz (a i + s / 2) (s / 2 + δ) δ (x i : UnitAddCircle) := by
  split_ifs with h
  · rw [Finset.prod_eq_one (fun i _ => upper_trapezoid_eq_one hδ (h i).1 (h i).2)]
  · exact Finset.prod_nonneg (fun i _ => trapezoid_nonneg₂ _ _ _ _)

end BoxIndicatorTrapezoidBounds

namespace TorusEquidistribution

open Finset Filter Topology MeasureTheory PadicSections.G.TrapezoidIntegral PadicSections.G.BoxIndicatorTrapezoidBounds

theorem d4i_holds : PadicSections.G.RankAndEquidistribution.D4i := by
  intro t L q hq Om _ w y hw0 hw1 hk b hb
  have hQPositive : (0 : ℝ) < (q : ℝ) ^ L := by
    have : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ((q : ℝ) ^ L)⁻¹ := ⟨_, rfl⟩
  have hspos : 0 < s := hs ▸ inv_pos.mpr hQPositive
  obtain ⟨a, ha⟩ : ∃ a : Fin t → ℝ, a = fun i => (b i : ℝ) / (q : ℝ) ^ L := ⟨_, rfl⟩
  have ha0 : ∀ i, 0 ≤ a i := fun i => by rw [ha]; exact div_nonneg (Nat.cast_nonneg _) hQPositive.le
  have hend : ∀ i, ((b i : ℝ) + 1) / (q : ℝ) ^ L = a i + s := fun i => by
    rw [ha, hs, add_div, one_div]
  have has : ∀ i, a i + s ≤ 1 := by
    intro i
    have h' : b i + 1 ≤ q ^ L := hb i
    have : ((b i : ℝ) + 1) ≤ (q : ℝ) ^ L := by exact_mod_cast h'
    rw [← hend]; exact (div_le_one hQPositive).mpr this
  have hlo : ∀ i, (b i : ℝ) / (q : ℝ) ^ L = a i := fun i => by rw [ha]
  have hF : ∀ n, (∑ o, w n o * (if (∀ i, a i ≤ Int.fract (y n o i) ∧ Int.fract (y n o i) < a i + s)
      then 1 else 0)) = ∑ o ∈ Finset.univ.filter (fun o => ∀ i,
          (b i : ℝ) / (q : ℝ) ^ L ≤ Int.fract (y n o i) ∧
            Int.fract (y n o i) < ((b i : ℝ) + 1) / (q : ℝ) ^ L), w n o := by
    intro n
    simp only [hend, hlo]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs <;> simp
  rw [← inv_pow, ← hs]
  refine Tendsto.congr hF (tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩)
  · have hcont : Tendsto (fun u : ℝ => (s - 2 * u) ^ t) (𝓝 0) (𝓝 (s ^ t)) := by
      have h0 : Continuous (fun u : ℝ => (s - 2 * u) ^ t) := by fun_prop
      simpa using h0.tendsto 0
    have e1 : ∀ᶠ u in 𝓝 (0 : ℝ), c < (s - 2 * u) ^ t ∧ u ≤ s / 2 :=
      (hcont.eventually (lt_mem_nhds hc)).and (Iic_mem_nhds (by linarith))
    obtain ⟨δ, ⟨hδc, hδs⟩, hδ0⟩ :=
      ((e1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have hδ0' : 0 < δ := hδ0
    have hlim := PadicSections.G.FourierProductLimit.tendsto_prod w y hw0 hw1 hk
      (fun i => tz (a i + s / 2) (s / 2) δ)
    have hI : c < ∏ i, ∫ z, tz (a i + s / 2) (s / 2) δ z := by
      refine lt_of_lt_of_le hδc ?_
      calc (s - 2 * δ) ^ t = ∏ _i : Fin t, (s - 2 * δ) := by simp
        _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => by linarith) (fun i _ => by
            have := le_integral_trapezoid (a i + s / 2) (s / 2) δ hδ0' hδs (by linarith [has i, ha0 i])
            linarith)
    filter_upwards [hlim.eventually (lt_mem_nhds hI)] with n hn
    exact lt_of_lt_of_le hn (Finset.sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (prod_lower_le a s δ hδ0' ha0 has (y n o)) (hw0 n o))
  · have hcont : Tendsto (fun u : ℝ => (s + 2 * u) ^ t) (𝓝 0) (𝓝 (s ^ t)) := by
      have h0 : Continuous (fun u : ℝ => (s + 2 * u) ^ t) := by fun_prop
      simpa using h0.tendsto 0
    have e1 : ∀ᶠ u in 𝓝 (0 : ℝ), (s + 2 * u) ^ t < c := hcont.eventually (gt_mem_nhds hc)
    obtain ⟨δ, hδc, hδ0⟩ :=
      ((e1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    have hδ0' : 0 < δ := hδ0
    have hlim := PadicSections.G.FourierProductLimit.tendsto_prod w y hw0 hw1 hk
      (fun i => tz (a i + s / 2) (s / 2 + δ) δ)
    have hI : ∏ i, ∫ z, tz (a i + s / 2) (s / 2 + δ) δ z < c := by
      refine lt_of_le_of_lt ?_ hδc
      calc ∏ i, ∫ z, tz (a i + s / 2) (s / 2 + δ) δ z ≤ ∏ _i : Fin t, (s + 2 * δ) :=
            Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun z => trapezoid_nonneg₂ _ _ _ _)
              (fun i _ => by
                have := integral_trapezoid_le (a i + s / 2) (s / 2) δ hδ0' (by linarith)
                linarith)
        _ = (s + 2 * δ) ^ t := by simp
    filter_upwards [hlim.eventually (gt_mem_nhds hI)] with n hn
    exact lt_of_le_of_lt (Finset.sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (le_prod_upper a s δ hδ0' (y n o)) (hw0 n o)) hn

end TorusEquidistribution
end G
end PadicSections
