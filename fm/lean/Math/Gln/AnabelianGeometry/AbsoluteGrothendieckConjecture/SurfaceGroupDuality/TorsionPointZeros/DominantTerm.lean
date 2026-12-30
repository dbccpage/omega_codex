import Mathlib

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
open Filter Topology

theorem hasSum_ne {ι E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E] (g : ι → E) (i0 : ι)
    (h0 : 0 < ‖g i0‖) (hlt : ∀ i : ι, i ≠ i0 → ‖g i‖ < ‖g i0‖) (hs : HasSum g 0) : False := by
  classical
  have ht : Tendsto (fun F : Finset ι => ∑ i ∈ F, g i) atTop (𝓝 0) := hs
  have h1 : ∀ᶠ F : Finset ι in atTop, ‖∑ i ∈ F, g i‖ < ‖g i0‖ := by
    have := ht.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds h0)
  have h2 : ∀ᶠ F : Finset ι in atTop, {i0} ≤ F := eventually_ge_atTop _
  obtain ⟨F, hF1, hF2⟩ := (h1.and h2).exists
  have hi0 : i0 ∈ F := hF2 (Finset.mem_singleton_self _)
  rw [← Finset.add_sum_erase F g hi0] at hF1
  have hr : ‖∑ i ∈ F.erase i0, g i‖ < ‖g i0‖ := by
    rcases (F.erase i0).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty, norm_zero]; exact h0
    · refine (hne.norm_sum_le_sup'_norm g).trans_lt ?_
      rw [Finset.sup'_lt_iff]
      exact fun i hi => hlt i (Finset.ne_of_mem_erase hi)
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hr), max_eq_left hr.le] at hF1
  exact lt_irrefl _ hF1

end AbsoluteGrothendieck.ProPSurfaceGroupDuality.TorsionPointZeros
