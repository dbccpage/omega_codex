import Gln.GaussianModel.AllRanks.Theta.FirstLeg.DivisorSplitting
import Gln.GaussianModel.AllRanks.Twisted.DualTwist

noncomputable section

namespace Grand.Theta

open Filter Topology MeasureTheory 𝔸 Scalar Test Twisted Function

variable {n N : ℕ} [HasField n] {K : Set (Fin n → 𝔸)} {σ : Test (Fin n) ℝ} {C : ℝ} {h : Test (Fin n) ℝ → ℝ}

theorem weight_tw (x : Fin n → 𝔸) : weight (tw x) = weight x := by rw [weight, tw_apply, norm_real_twist, weight]

theorem norm_embed_twist (S : Test (Fin n) ℂ) : ‖embed (twist n • S)‖ ≤ ‖embed S‖ := norm_embed_le_iff.2 fun x => by
  rw [transform_twist, twist_test, ← weight_tw x]; exact le_embed S _

theorem hat_twist (φ : Test (Fin n) ℝ) (x) : Test.hat (twist n • φ) x = Test.hat φ (tw x) := transform_twist x (toComplex φ)

theorem isChebyshev_twist (k : IsChebyshev C h) : IsChebyshev C fun φ => h (twist n • φ) := ⟨k.1, fun s p φ M c z p0 l spread => by
  have := k.1
  refine (k.sum_le s p (twist n • φ ·) (c := c) z p0 (fun a m x ne => (finite_twist_mem n).1 (l a m (tw x) (by rwa [← twist_test]))) fun β t m x m0 le => ?_).trans ?_
  · simp only [hat_twist]
    refine spread t m (tw <| x ·) m0 fun R r N z => le_of_eq_of_le (Finset.sum_congr ?_ fun _ _ => rfl) (le R r N z)
    ext a; simp only [Finset.mem_filter]; simp only [Scalar.box, Set.mem_ofPred_eq, tw_apply, norm_real_twist, finite_twist_mem]
  · refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun a m => mul_le_mul_of_nonneg_left (decay_le fun x => ?_) (p0 a m)) le_rfl) (by positivity)
    rw [← weight_tw, twist_test]; exact norm_le_decay (φ a) (tw x)⟩

theorem exists_ffactor [NeZero n] (k : IsChebyshev C h) (z : N ≠ 0) : ∃ (γ : (Fin n → 𝔸) → ℝ) (s : ℝ), (∀ ξ, 0 ≤ γ ξ) ∧ (farMean n).Le γ s ∧
    (∀ R M, M ≠ 0 → ∃ b, ∀ ξ ∈ Scalar.box n R M, γ ξ ≤ b) ∧ ∀ ξ S, S.level ∣ N → h (realPartWave (tw ξ) S) ≤ γ ξ * ‖embed S‖ := by
  obtain ⟨γ, s, γ0, mean, bound, le⟩ := exists_factor (isChebyshev_twist k) z
  refine ⟨γ, s, γ0, mean, bound, fun ξ S l => le_trans (le_of_eq (congrArg h (Test.ext fun x => ?_)))
    ((le ξ (twist n • S) (by rwa [level_twist])).trans (mul_le_mul_of_nonneg_left (norm_embed_twist S) (γ0 ξ)))⟩
  rw [twist_test, wavy_apply_eq_re_conj_psi_mul, wavy_apply_eq_re_conj_psi_mul, twist_test, tw_tw, tw_dot]

def fieldInvFourier : Test (Fin n) ℝ →ₗ[ℝ] Test (Fin n) ℂ := check ∘ₗ ⟨⟨(twist n • ·), smul_add _⟩, smul_comm _⟩

theorem fieldInvFourier_eq (σ : Test (Fin n) ℝ) : fieldInvFourier σ = check (twist n • σ) := rfl

@[simp] theorem transform_fieldInvFourier (σ : Test (Fin n) ℝ) (x) : transform (fieldInvFourier σ) x = σ (tw x) := by rw [fieldInvFourier_eq, transform_check, toComplex_apply, twist_test]

theorem level_fieldInvFourier (σ : Test (Fin n) ℝ) : (fieldInvFourier σ).level ∣ σ.level := (level_check _).trans (level_twist σ).dvd

theorem twist_translate (ξ) (σ : Test (Fin n) ℝ) : twist n • Test.translate ξ σ = Test.translate (tw ξ) (twist n • σ) := Test.ext fun x => by
  rw [twist_test, Test.translate_apply, Test.translate_apply, twist_test, map_sub tw, tw_tw]

theorem fmirror_translate (ξ) (σ : Test (Fin n) ℝ) : realPartFourierTransform (Test.translate (-ξ) σ) = realPartWave (tw ξ) (fieldInvFourier σ) := by
  rw [fmirror_eq', twist_translate, map_neg tw, mirror_translate, fieldInvFourier_eq]

theorem exists_splits_fieldInvFourier [NeZero n] (c : HasCompactSupport σ) (mass : ∫ x, σ x = 0) (k : IsCompact K) (d : Disjoint K (tsupport σ)) :
    ∃ t, Splits (tw ⁻¹' K) (fieldInvFourier (σ - Test.translate t σ)) ∧ Splits (tw ⁻¹' K) (fieldInvFourier (Test.translate t σ)) := by
  have e : ⇑(twist n • σ) = σ ∘ tw := funext (twist_test · σ)
  obtain ⟨t, s⟩ := exists_splits (σ := twist n • σ) (K := tw ⁻¹' K) (e ▸ c.comp_homeomorph tw.toHomeomorph) (by rw [e]; exact (integral_tw σ).trans mass)
    (tw.toHomeomorph.isCompact_preimage.2 k) (by rw [e]; exact (d.preimage tw).mono_right (continuous_tw.closure_preimage_subset (support σ)))
  exact ⟨tw t, by simpa only [fieldInvFourier_eq, smul_sub, twist_translate, tw_tw] using s⟩

end Grand.Theta
