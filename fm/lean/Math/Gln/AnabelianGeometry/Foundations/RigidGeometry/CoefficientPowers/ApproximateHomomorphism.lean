import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.CoefficientLifting.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem isApproximateHom_pow_prime_pow {S : Type} [NormedField S] [IsUltrametricDist S] {l f : ℕ} (hl : l.Prime) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hlρ : ‖(l : S)‖ ≤ ρ) : IsApproximateHom (fun x : S => x ^ l ^ f) ρ := by
  have hq : 0 < l ^ f := pow_pos hl.pos f
  refine ⟨by simpa using hρ0, fun x y hx hy => ⟨?_, ?_, ?_⟩⟩
  · show ‖x ^ l ^ f‖ ≤ max ‖x‖ ρ
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hx hq.ne').trans (le_max_left _ _)
  · show ‖(x + y) ^ l ^ f - x ^ l ^ f - y ^ l ^ f‖ ≤ ρ
    obtain ⟨k, hk⟩ : ∃ k, l ^ f = k + 1 := ⟨l ^ f - 1, by omega⟩
    have hdiv : ∀ m < k, l ∣ (k + 1).choose (m + 1) := by
      intro m hm
      have hd : l ∣ (l ^ f).choose (m + 1) := hl.dvd_choose_pow (by omega) (by rw [hk]; omega)
      rwa [hk] at hd
    rw [hk, add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, one_mul, Nat.sub_self, Nat.choose_zero_right,
      Nat.sub_zero]
    have e : (∑ m ∈ Finset.range k, x ^ (m + 1) * y ^ (k + 1 - (m + 1)) * ((k + 1).choose (m + 1) : S) +
        y ^ (k + 1) + x ^ (k + 1)) - x ^ (k + 1) - y ^ (k + 1) =
        ∑ m ∈ Finset.range k, x ^ (m + 1) * y ^ (k + 1 - (m + 1)) * ((k + 1).choose (m + 1) : S) := by ring
    rw [e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun m hm => ?_
    obtain ⟨c, hc⟩ := hdiv m (Finset.mem_range.1 hm)
    rw [hc, Nat.cast_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 := pow_le_one₀ (norm_nonneg x) hx (n := m + 1)
    have h2 := pow_le_one₀ (norm_nonneg y) hy (n := k + 1 - (m + 1))
    have h3 := IsUltrametricDist.norm_natCast_le_one S c
    have h4 : ‖(l : S)‖ * ‖(c : S)‖ ≤ ρ := by nlinarith [norm_nonneg (l : S), norm_nonneg (c : S)]
    calc ‖x‖ ^ (m + 1) * ‖y‖ ^ (k + 1 - (m + 1)) * (‖(l : S)‖ * ‖(c : S)‖)
        ≤ 1 * 1 * ρ := by
          gcongr
      _ = ρ := by ring
  · show ‖(x * y) ^ l ^ f - x ^ l ^ f * y ^ l ^ f‖ ≤ ρ
    simp [mul_pow, hρ0]
end PadicSections.G.LocalCurveModels
