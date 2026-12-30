import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem norm_mul_le_norm_sum_of_incongruent {F : Type*} [NormedField F] [IsUltrametricDist F] {ι : Type*}
    (s : Finset ι) (c x : ι → F) (ex : ι → ℤ) (P : ℝ) (d : ℤ) (hP0 : 0 < P) (hP1 : P < 1)
    (hx : ∀ k ∈ s, ‖x k‖ = P ^ ex k)
    (hex : ∀ i ∈ s, ∀ j ∈ s, ∀ t : ℤ, ex i = ex j + d * t → i = j)
    (hc : ∀ k ∈ s, c k ≠ 0 → ∃ t : ℤ, ‖c k‖ = P ^ (d * t)) :
    ∀ k ∈ s, ‖c k * x k‖ ≤ ‖∑ i ∈ s, c i * x i‖ := by
  intro k hk
  by_cases hck : c k = 0
  · simp [hck]
  have hxne : ∀ i ∈ s, x i ≠ 0 := fun i hi h => by
    have := hx i hi; rw [h, norm_zero] at this; exact (zpow_pos hP0 (ex i)).ne' this.symm
  set s' := s.filter (fun i => c i * x i ≠ 0) with hs'
  have hsum : ∑ i ∈ s, c i * x i = ∑ i ∈ s', c i * x i := (Finset.sum_filter_ne_zero _).symm
  have hk' : k ∈ s' := Finset.mem_filter.2 ⟨hk, mul_ne_zero hck (hxne k hk)⟩
  have hnorm : ∀ i ∈ s', ∃ t : ℤ, ‖c i * x i‖ = P ^ (d * t + ex i) := by
    intro i hi
    obtain ⟨his, hne⟩ := Finset.mem_filter.1 hi
    obtain ⟨t, ht⟩ := hc i his (left_ne_zero_of_mul hne)
    exact ⟨t, by rw [norm_mul, ht, hx i his, zpow_add₀ hP0.ne']⟩
  have hpw : Set.Pairwise (s' : Set ι) (fun i j => ‖c i * x i‖ ≠ ‖c j * x j‖) := by
    intro i hi j hj hij heq
    obtain ⟨ti, hti⟩ := hnorm i hi
    obtain ⟨tj, htj⟩ := hnorm j hj
    rw [hti, htj] at heq
    have h2 := zpow_right_injective₀ hP0 hP1.ne heq
    apply hij
    exact hex i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 (tj - ti) (by linarith)
  rw [hsum, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨k, hk'⟩ hpw]
  exact Finset.le_sup' (fun i => ‖c i * x i‖) hk'

end PadicSections.G.SectionDatumSenTheory
