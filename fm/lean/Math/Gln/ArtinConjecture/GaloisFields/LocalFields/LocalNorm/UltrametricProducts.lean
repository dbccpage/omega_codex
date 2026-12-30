import Mathlib
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LocalNormPrimesOver

section MC
variable {X Y : Type} [NormedField X] [NormedField Y]

theorem lt_one_of_lt_one (φ : X →+* Y) (hφ : Continuous φ) {z : X} (hz : ‖z‖ < 1) : ‖φ z‖ < 1 := by
  have h1 : Filter.Tendsto (fun n : ℕ => z ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz
  have h2 : Filter.Tendsto (fun n : ℕ => φ z ^ n) Filter.atTop (nhds 0) := by
    have := (hφ.tendsto 0).comp h1
    simpa [Function.comp_def, map_pow, map_zero] using this
  have h3 := h2.norm
  rw [norm_zero] at h3
  obtain ⟨n, hn⟩ := (h3.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  have := hn (n+1) (by omega)
  rw [norm_pow] at this
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this

theorem le_one_of_le_one (φ : X →+* Y) (hφ : Continuous φ) {t : X} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    {z : X} (hz : ‖z‖ ≤ 1) : ‖φ z‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have hpos : 0 < ‖φ t‖ := norm_pos_iff.2 ((map_ne_zero φ).2 ht0)
  have hlt : ∀ n : ℕ, ‖φ z‖ ^ n * ‖φ t‖ < 1 := by
    intro n
    have : ‖z ^ n * t‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖z‖ ^ n * ‖t‖ ≤ 1 * ‖t‖ := by gcongr; exact pow_le_one₀ (norm_nonneg _) hz
        _ < 1 := by rw [one_mul]; exact ht
    have := lt_one_of_lt_one φ hφ this
    rwa [map_mul, map_pow, norm_mul, norm_pow] at this
  have ht' := tendsto_pow_atTop_atTop_of_one_lt h
  obtain ⟨n, hn⟩ := (ht'.eventually_gt_atTop (1 / ‖φ t‖)).exists
  have := hlt n
  rw [div_lt_iff₀ hpos] at hn
  linarith

theorem le_one_of_map_le_one (φ : X →+* Y) (hφ : Continuous φ) {z : X} (hz : ‖φ z‖ ≤ 1) :
    ‖z‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have hz0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at h; linarith
  have : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  have h2 := lt_one_of_lt_one φ hφ this
  rw [map_inv₀, norm_inv] at h2
  have hpos : 0 < ‖φ z‖ := norm_pos_iff.2 ((map_ne_zero φ).2 hz0)
  have : 1 < ‖φ z‖ := by rwa [inv_lt_one₀ hpos] at h2
  linarith

theorem norm_le_iff (φ : X →+* Y) (hφ : Continuous φ) {t : X} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    (z s : X) (hs : s ≠ 0) : ‖z‖ ≤ ‖s‖ ↔ ‖φ z‖ ≤ ‖φ s‖ := by
  have hs1 : 0 < ‖s‖ := norm_pos_iff.2 hs
  have hs2 : 0 < ‖φ s‖ := norm_pos_iff.2 ((map_ne_zero φ).2 hs)
  have key : ‖z / s‖ ≤ 1 ↔ ‖φ (z / s)‖ ≤ 1 :=
    ⟨le_one_of_le_one φ hφ ht0 ht, le_one_of_map_le_one φ hφ⟩
  rw [map_div₀, norm_div, norm_div, div_le_one hs1, div_le_one hs2] at key
  exact key

theorem norm_map_eq_one (φ : X →+* Y) (hφ : Continuous φ) {t : X} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    {z : X} (hz : ‖z‖ = 1) : ‖φ z‖ = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := (norm_le_iff φ hφ ht0 ht z 1 one_ne_zero).1 (by simp [hz])
  have h2 := (norm_le_iff φ hφ ht0 ht 1 z hz0).1 (by simp [hz])
  simp only [map_one, norm_one] at h1 h2
  exact le_antisymm h1 h2

theorem norm_eq_one_of_map (φ : X →+* Y) (hφ : Continuous φ) {t : X} (ht0 : t ≠ 0) (ht : ‖t‖ < 1)
    {z : X} (hz : ‖φ z‖ = 1) : ‖z‖ = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h1 := (norm_le_iff φ hφ ht0 ht z 1 one_ne_zero).2 (by simp [hz])
  have h2 := (norm_le_iff φ hφ ht0 ht 1 z hz0).2 (by simp [hz])
  simp only [norm_one] at h1 h2
  exact le_antisymm h1 h2
end MC

theorem norm_finprod_sub_one {Y : Type} [NormedField Y] [IsUltrametricDist Y] {ι : Type}
    (g : ι → Y) {r : ℝ} (hr : r ≤ 1) (hr0 : 0 ≤ r) (hg : ∀ i, ‖g i - 1‖ ≤ r) :
    ‖(∏ᶠ i, g i) - 1‖ ≤ r := by
  classical
  have hfin : ∀ s : Finset ι, ‖(∏ i ∈ s, g i) - 1‖ ≤ r := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hr0
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have e : g a * ∏ i ∈ s, g i - 1 = g a * ((∏ i ∈ s, g i) - 1) + (g a - 1) := by ring
      rw [e]
      have hga : ‖g a‖ ≤ 1 := by
        have : g a = (g a - 1) + 1 := by ring
        rw [this]; refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
        simp only [norm_one]; exact max_le (le_trans (hg a) hr) le_rfl
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hg a))
      rw [norm_mul]
      calc ‖g a‖ * ‖(∏ i ∈ s, g i) - 1‖ ≤ 1 * r := by gcongr
        _ = r := one_mul r
  by_cases h : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g h]; exact hfin _
  · rw [finprod_of_infinite_mulSupport h]; simpa using hr0

end ArtinGaloisProofs.LocalNormPrimesOver
