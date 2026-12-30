import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.Characters

namespace PadicSections
namespace Y

theorem independentAtMostFourOfFour_holds : IndependentAtMostFourOfFour := by
  intro q _ d x hd h I hI
  obtain ⟨J, hIJ, hJ⟩ := Finset.exists_superset_card_eq hI (by simpa using hd)
  exact (h J hJ).comp (fun i : I => (⟨i.1, hIJ i.2⟩ : J))
    (fun a b hab => Subtype.ext (show a.1 = b.1 from congrArg (fun j : J => (j : Fin d)) hab))

private lemma exists_lower_bound_primitive_combination_of_support (q : ℕ) [Fact q.Prime] {d : ℕ} (x : Fin d → ℂ_[q]) (I : Finset (Fin d))
    (hI : LinearIndependent ℚ_[q] (fun i : I => x i)) :
    ∃ c : ℕ, ∀ n : Fin d → ℤ, ExponentSupport n = I → (∃ i, ¬ (q : ℤ) ∣ n i) →
      (q : ℝ) ^ (-(c : ℤ)) < ‖∑ i, (n i : ℂ_[q]) * x i‖ := by
  classical
  let L : (I → ℚ_[q]) →ₗ[ℚ_[q]] ℂ_[q] := Fintype.linearCombination ℚ_[q] (fun i : I => x i)
  have hL : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    have := Fintype.linearIndependent_iff.mp hI g (by simpa [L, Fintype.linearCombination_apply] using hg)
    funext i; exact this i
  obtain ⟨K, hKpos, hK⟩ := L.exists_antilipschitzWith hL
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  have hK0 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hKr : (0 : ℝ) < (K : ℝ)⁻¹ := inv_pos.mpr hK0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hKr (inv_lt_one_of_one_lt₀ hq)
  refine ⟨N, fun n hn hprim => ?_⟩
  obtain ⟨i0, hi0⟩ := hprim
  have hi0I : i0 ∈ I := by
    rw [← hn]
    simp only [ExponentSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h0
    exact hi0 (by rw [h0]; exact dvd_zero _)
  let v : I → ℚ_[q] := fun i => (n i : ℚ_[q])
  have h1 : ∑ i, (n i : ℂ_[q]) * x i = ∑ i ∈ I, (n i : ℂ_[q]) * x i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ I)
    intro i _ hi
    rw [← hn] at hi
    simp only [ExponentSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have h2 : L v = ∑ i ∈ I, (n i : ℂ_[q]) * x i := by
    simp only [L, v, Fintype.linearCombination_apply]
    rw [Finset.sum_coe_sort I (fun i => (n i : ℚ_[q]) • x i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_intCast]
  have hv1 : (1 : ℝ) ≤ ‖v‖ := by
    have hle := norm_le_pi_norm v ⟨i0, hi0I⟩
    have hnot : ¬ ‖(n i0 : ℚ_[q])‖ < 1 := fun hlt => hi0 (Padic.norm_intCast_lt_one_iff.mp hlt)
    exact le_trans (not_lt.mp hnot) hle
  have hd := hK.le_mul_dist v 0
  rw [dist_zero_right, map_zero, dist_zero_right] at hd
  have hb : (K : ℝ)⁻¹ ≤ ‖L v‖ := by
    have h3 : (1 : ℝ) ≤ K * ‖L v‖ := le_trans hv1 hd
    calc (K : ℝ)⁻¹ = (K : ℝ)⁻¹ * 1 := by ring
      _ ≤ (K : ℝ)⁻¹ * (K * ‖L v‖) := by gcongr
      _ = ‖L v‖ := inv_mul_cancel_left₀ (ne_of_gt hK0) _
  rw [zpow_neg, zpow_natCast, ← inv_pow, h1, ← h2]
  exact lt_of_lt_of_le hN hb

theorem primitiveCombinationLowerBound_holds : PrimitiveCombinationLowerBound := by
  intro q _ d x hx
  classical
  have hex : ∀ I : Finset (Fin d), ∃ c : ℕ, I.card ≤ 4 → ∀ n : Fin d → ℤ, ExponentSupport n = I →
      (∃ i, ¬ (q : ℤ) ∣ n i) → (q : ℝ) ^ (-(c : ℤ)) < ‖∑ i, (n i : ℂ_[q]) * x i‖ := by
    intro I
    by_cases hI : I.card ≤ 4
    · obtain ⟨c, hc⟩ := exists_lower_bound_primitive_combination_of_support q x I (hx I hI)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose f hf using hex
  refine ⟨((∑ I, f I : ℕ) : ℤ), fun n hn hprim => ?_⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
  have hle : f (ExponentSupport n) ≤ ∑ I, f I :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hz : -(((∑ I, f I : ℕ) : ℤ)) ≤ -((f (ExponentSupport n) : ℕ) : ℤ) := by
    have : ((f (ExponentSupport n) : ℕ) : ℤ) ≤ ((∑ I, f I : ℕ) : ℤ) := by exact_mod_cast hle
    omega
  exact lt_of_le_of_lt (zpow_le_zpow_right₀ hq hz) (hf _ hn n rfl hprim)

end Y
end PadicSections
