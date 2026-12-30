import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.ZetaEstimates.MixedEmbeddingSummability

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace

theorem sh_alg {wx wy A B c r P E D s : ℝ} (hc : 0 < c) (hr : 0 < r) (hP : 0 < P) (_hE : 0 ≤ E) (hy : 0 ≤ wy ∧ wy ≤ 1)
    (hw : |wx - wy| * r ≤ D) (hA : c * P ≤ A) (hAB : |A - B| ≤ E * P / r) (hT : 2 * E / c ≤ r) (h1 : A ≠ 0 → 1 ≤ A) (h2 : B ≠ 0 → 1 ≤ B)
    (hs : 1 < s) (ht : s < 2) : |wx * A ^ (-s) - wy * B ^ (-s)| ≤ (2 * D / c + 8 * E / c ^ 2) / (P * r) := by
  have hm : 0 < c * P / 2 := by positivity
  have q : E * P / r ≤ c * P / 2 := by
    rw [div_le_iff₀ hc] at hT
    rw [div_le_iff₀ hr]; nlinarith
  have hA' : c * P / 2 ≤ A := by linarith
  have hB' : c * P / 2 ≤ B := by linarith [abs_le.1 hAB]
  have a1 := h1 (hm.trans_le hA').ne'
  have b1 := h2 (hm.trans_le hB').ne'
  have i := sh_inv hm hA' a1 hs
  have j := sh_rpow hm hA' hB' a1 b1 hs ht
  have e : wx * A ^ (-s) - wy * B ^ (-s) = (wx - wy) * A ^ (-s) + wy * (A ^ (-s) - B ^ (-s)) := by ring
  have e2 : (2 * D / c + 8 * E / c ^ 2) / (P * r) = D / r * (1 / (c * P / 2)) + 1 / (c * P / 2) * (2 * (E * P / r / (c * P / 2))) := by
    field_simp
    ring
  have hw' : |wx - wy| ≤ D / r := (le_div_iff₀ hr).2 hw
  have n0 : 0 ≤ A ^ (-s) := Real.rpow_nonneg (by linarith) _
  rw [e, e2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg n0]
    exact mul_le_mul hw' i n0 ((abs_nonneg _).trans hw')
  · rw [abs_mul, abs_of_nonneg hy.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hy.2).trans (j.trans ?_)
    gcongr

theorem zeta_estimate_two_of_lemmas : WeightFunctionExistence → ExistsNonnegWeightOnIntegers := by
  classical
  intro hW K _ _
  obtain ⟨w, c, C, hc, w1, w2, w3, w4⟩ := hW K
  have w0 : w 0 = 0 := by
    by_contra h
    exact (w2 0 h).1 rfl
  have N1 : ∀ a : 𝓞 K, mixedEmbedding.norm (mixedEmbedding K a) ≠ 0 → 1 ≤ mixedEmbedding.norm (mixedEmbedding K a) := fun a h => by
    rw [sh_norm] at h ⊢
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.cast_ne_zero.1 h)
  let F : ℝ → mixedSpace K → ℝ := fun s x => w x * mixedEmbedding.norm x ^ (-s)
  have F0 : ∀ s x, 0 ≤ F s x := fun s x => mul_nonneg (w1 _).1 (Real.rpow_nonneg (mixedEmbedding.norm_nonneg _) _)
  refine ⟨fun s a => F s (mixedEmbedding K a), fun s a => F0 _ _, fun s => by simp [F, w0], fun s a ha => ?_, fun h => ?_⟩
  · have hn : mixedEmbedding.norm (mixedEmbedding K a) ≠ 0 := by
      rw [sh_norm, Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact ha
    have := (w4 _ hn).mul_right (mixedEmbedding.norm (mixedEmbedding K a) ^ (-s))
    rw [one_mul] at this
    rw [← sh_norm]
    have e : ∀ u : (𝓞 K)ˣ, mixedEmbedding K ((u * a : 𝓞 K) : K) = u • mixedEmbedding K a := fun u =>
      (unit_smul_eq_iff_mul_eq.2 rfl).symm
    simp only [F, e, norm_unit_smul]
    exact this
  set d := Module.finrank ℚ K with hd
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ‖mixedEmbedding K h‖ := ⟨_, rfl⟩
  have H0 : 0 ≤ H := by rw [hH]; exact norm_nonneg _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 3 ^ d * d * H / 3 := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 2 * (C * H) / c + 8 * E / c ^ 2 := ⟨_, rfl⟩
  obtain ⟨T, hT0⟩ : ∃ T : ℝ, T = 2 * (H + 2 * E / c) := ⟨_, rfl⟩
  have T1 : 0 ≤ 2 * E / c := by positivity
  refine ⟨fun a => (if a = 0 then 1 else 0) + (T ^ (d + 1) + |G| * 2 ^ (d + 1)) * ‖mixedEmbedding K a‖⁻¹ ^ (d + 1),
    (hasSum_ite_eq (0 : 𝓞 K) (1 : ℝ)).summable.add (sh_sum.mul_left _), fun s hs ht a => ?_⟩
  have F1 : ∀ a : 𝓞 K, F s (mixedEmbedding K a) ≤ 1 := fun a => by
    refine mul_le_one₀ (w1 _).2 (Real.rpow_nonneg (mixedEmbedding.norm_nonneg _) _) ?_
    by_cases h0 : mixedEmbedding.norm (mixedEmbedding K a) = 0
    · rw [h0, Real.zero_rpow (by linarith)]; exact zero_le_one
    · exact Real.rpow_le_one_of_one_le_of_nonpos (N1 a h0) (by linarith)
  have D1 : |F s (mixedEmbedding K (a + h : 𝓞 K)) - F s (mixedEmbedding K a)| ≤ 1 :=
    abs_le.2 ⟨by linarith [F1 a, F0 s (mixedEmbedding K (a + h : 𝓞 K))], by linarith [F1 (a + h), F0 s (mixedEmbedding K a)]⟩
  have key : ∀ (r : ℝ) (p q : 𝓞 K), 0 < r → 2 * E / c ≤ r → r ≤ ‖mixedEmbedding K p‖ → ‖mixedEmbedding K p‖ ≤ 3 * r →
      ‖mixedEmbedding K q‖ ≤ 3 * r → ‖mixedEmbedding K p - mixedEmbedding K q‖ = H → w (mixedEmbedding K p) ≠ 0 →
      |F s (mixedEmbedding K p) - F s (mixedEmbedding K q)| ≤ |G| / (r ^ d * r) := by
    intro r p q hr hT a1 a2 a3 a4 a5
    refine (sh_alg (D := C * H) hc hr (pow_pos hr d) E0 (w1 _) ?_ ?_ ?_ hT (N1 p) (N1 q) hs ht).trans
      (div_le_div_of_nonneg_right (hG.ge.trans (le_abs_self G)) (by positivity))
    · rw [← a4]
      exact (mul_le_mul_of_nonneg_left a1 (abs_nonneg _)).trans (w3 _ _)
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le a1 d) hc.le).trans (w2 _ a5).2
    · refine (sh_sc (by positivity) a2 a3).trans (le_of_eq ?_)
      rw [a4, ← hd, mul_pow]
      rw [hE]
      field_simp
  have T0 : 0 ≤ T := by linarith
  by_cases ha : a = 0
  · beta_reduce
    rw [if_pos ha]
    exact D1.trans (le_add_of_nonneg_right (by positivity))
  beta_reduce
  rw [if_neg ha, zero_add, add_mul]
  have x0 : 0 < ‖mixedEmbedding K a‖ := norm_pos_iff.2 (by simpa using ha)
  by_cases hb : ‖mixedEmbedding K a‖ ≤ T
  · refine D1.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [← mul_pow]
    exact one_le_pow₀ ((one_le_div x0).2 hb)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have e1 : mixedEmbedding K (a + h : 𝓞 K) = mixedEmbedding K a + mixedEmbedding K h := by simp
  have e2 : ‖mixedEmbedding K (a + h : 𝓞 K) - mixedEmbedding K a‖ = H := by rw [e1, add_sub_cancel_left, hH]
  have e3 := abs_le.1 (abs_norm_sub_norm_le (mixedEmbedding K (a + h : 𝓞 K)) (mixedEmbedding K a))
  rw [e2] at e3
  rw [hT0] at hb
  have e4 : |G| * 2 ^ (d + 1) * ‖mixedEmbedding K a‖⁻¹ ^ (d + 1) =
      |G| / ((‖mixedEmbedding K a‖ / 2) ^ d * (‖mixedEmbedding K a‖ / 2)) := by
    rw [← pow_succ, div_pow, inv_pow]
    field_simp
  rw [e4]
  by_cases c1 : w (mixedEmbedding K (a + h : 𝓞 K)) = 0
  · by_cases c2 : w (mixedEmbedding K a) = 0
    · simp only [F, c1, c2, zero_mul, sub_self, abs_zero]
      positivity
    · rw [abs_sub_comm]
      exact key _ a (a + h) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by rw [norm_sub_rev, e2]) c2
  · exact key _ (a + h) a (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) e2 c1
end ProPGrothendieck.MeasureValuedCocycles
