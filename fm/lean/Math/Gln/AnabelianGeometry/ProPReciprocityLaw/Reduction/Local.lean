import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Flat

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Reduction.IsFlat
open Filter Topology

variable {d : ℕ} {μ : (Fin d → ℚ) → ℝ} (h : IsFlat μ)
include h

theorem exists_gap_half : ∃ δ > 0, ∀ n : Fin d → ℤ,
    μ ((2⁻¹ : ℚ) • (Int.cast ∘ n)) < δ → μ ((2⁻¹ : ℚ) • (Int.cast ∘ n)) = 0 := by
  have gap (x : Fin d → ℚ) : ∀ᶠ δ in 𝓝 (0 : ℝ), μ x < δ → μ x = 0 := by
    rcases (h.nonneg x).eq_or_lt with hx | hx
    · exact .of_forall fun _ _ => hx.symm
    · exact (eventually_lt_nhds hx).mono fun _ h₁ h₂ => (h₁.asymm h₂).elim
  obtain ⟨δ, hδ, H⟩ := ((eventually_all_finite (Set.finite_Icc (0 : Fin d → ℤ) 1)).2
    fun n _ => gap ((2⁻¹ : ℚ) • (Int.cast ∘ n))).exists_gt
  refine ⟨δ, hδ, fun n => ?_⟩
  have e : (2⁻¹ : ℚ) • (Int.cast ∘ n : Fin d → ℚ) =
      (2⁻¹ : ℚ) • (Int.cast ∘ fun i => n i % 2) + Int.cast ∘ fun i => n i / 2 := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul, Int.emod_def]
    push_cast
    ring
  rw [e, h.periodic]
  exact H _ ⟨fun i => show 0 ≤ n i % 2 by omega, fun i => show n i % 2 ≤ 1 by omega⟩

theorem exists_forall_parallelogram_eq :
    ∃ δ > 0, ∀ x y, μ x < δ → μ y < δ → μ (x + y) + μ (x - y) = 2 * (μ x + μ y) := by
  obtain ⟨δ, hδ, H⟩ := h.exists_gap_half
  refine ⟨δ / 6, by positivity, fun x y hx hy => ?_⟩
  obtain ⟨n, hn⟩ := h.exists_parallelogram x y
  have le := h.sub_le (x + (2⁻¹ : ℚ) • (Int.cast ∘ n)) x
  rw [add_sub_cancel_left] at le
  have zero := H n <| by
    linarith [h.parallelogram_le x y, h.nonneg (y + (2⁻¹ : ℚ) • (Int.cast ∘ n))]
  rwa [h.add_of_eq_zero _ zero, h.add_of_eq_zero _ zero] at hn

theorem exists_forall_nsmul_eq :
    ∃ δ > 0, ∀ (k : ℕ) x, k ^ 2 * μ x < δ → μ (k • x) = k ^ 2 * μ x := by
  obtain ⟨δ, hδ, H⟩ := h.exists_forall_parallelogram_eq
  refine ⟨δ, hδ, fun k x => ?_⟩
  induction k using Nat.twoStepInduction with
  | zero => simp [h.map_zero]
  | one => simp
  | more k h₀ h₁ =>
    intro hk
    have small (j : ℕ) (hj : j ≤ k + 2) : j ^ 2 * μ x < δ :=
      hk.trans_le' (mul_le_mul_of_nonneg_right (by gcongr) (h.nonneg x))
    have := H ((k + 1) • x) x ((h.nsmul_le _ _).trans_lt (small _ (by omega)))
      (by simpa using small 1 (by omega))
    rw [show (k + 1) • x + x = (k + 2) • x by module, show (k + 1) • x - x = k • x by module,
      h₀ (small _ (by omega)), h₁ (small _ (by omega))] at this
    push_cast at this ⊢
    linarith

variable {N : ℕ}

theorem exists_nearest_part (hN : N ≠ 0) (hμ : IsDivisible μ N) (x : Fin d → ℚ) :
    ∃ n : Fin d → ℤ, N ^ 2 * μ ((N⁻¹ : ℚ) • (x + Int.cast ∘ n)) = μ x := by
  obtain ⟨δ, hδ, H⟩ := h.exists_forall_nsmul_eq
  obtain ⟨C, hC⟩ := hμ
  have cancel (y : Fin d → ℚ) : N • (N⁻¹ : ℚ) • y = y := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (N ^ 2 * C * μ x / δ) (by norm_num : (1 : ℝ) < 4)
  obtain ⟨n, hn⟩ := h.exists_inv_two_pow k x
  set u := ((2 : ℚ) ^ k)⁻¹ • (x + Int.cast ∘ n) with hu
  obtain ⟨m, hm⟩ := hC u
  have small : N ^ 2 * (C * μ u) < δ := by
    rw [div_lt_iff₀ hδ, hn] at hk
    exact lt_of_mul_lt_mul_left (a := 4 ^ k) (by linarith) (by positivity)
  have eq := H N ((N⁻¹ : ℚ) • (u + Int.cast ∘ m)) (small.trans_le' (by gcongr))
  rw [cancel, h.periodic] at eq
  refine ⟨fun i => n i + 2 ^ k * m i, le_antisymm ?_ ((h.nsmul_le _ _).trans' ?_)⟩
  · have e : (N⁻¹ : ℚ) • (x + Int.cast ∘ fun i => n i + 2 ^ k * m i) =
        2 ^ k • (N⁻¹ : ℚ) • (u + Int.cast ∘ m) := by
      ext i
      simp only [hu, Pi.smul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul]
      rw [nsmul_eq_mul]
      push_cast
      field_simp
      ring
    rw [e, hn, eq, mul_left_comm]
    gcongr
    refine (h.nsmul_le _ _).trans_eq ?_
    rw [Nat.cast_pow, pow_right_comm]
    norm_num
  · rw [cancel, h.periodic]

theorem exists_nearest_pow_part (hN : N ≠ 0) (hμ : IsDivisible μ N) (x : Fin d → ℚ) (k : ℕ) :
    ∃ n : Fin d → ℤ, (N ^ k) ^ 2 * μ (((N : ℚ) ^ k)⁻¹ • (x + Int.cast ∘ n)) = μ x := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := h.exists_nearest_part hN hμ (((N : ℚ) ^ k)⁻¹ • (x + Int.cast ∘ n))
    refine ⟨fun i => n i + N ^ k * m i, ?_⟩
    rw [← hn, ← hm, pow_succ (N : ℝ) k, mul_pow, mul_assoc]
    congr 3
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem exists_div_pow_ne_zero (hN : 1 < N) (hμ : IsDivisible μ N) (h₀ : μ ≠ 0) :
    ∃ (k : ℕ) (m : Fin d → ℤ), (μ fun i => m i / N ^ k) ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₀
  obtain ⟨δ, hδ, H⟩ := h.exists_forall_nsmul_eq
  obtain ⟨M, hM, m, hm⟩ := exists_nsmul_eq_intCast x
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M ^ 2 * μ x / δ)
    (one_lt_pow₀ (Nat.one_lt_cast.2 hN) two_ne_zero : (1 : ℝ) < N ^ 2)
  obtain ⟨n, hn⟩ := h.exists_nearest_pow_part (by omega) hμ x k
  rw [div_lt_iff₀ hδ, pow_right_comm] at hk
  rw [← hn] at hk hx
  refine ⟨k, fun i => m i + M * n i, ?_⟩
  have e : (fun i => ((m i + M * n i : ℤ) : ℚ) / N ^ k) =
      M • ((N : ℚ) ^ k)⁻¹ • (x + Int.cast ∘ n) := by
    rw [smul_comm, smul_add, hm]
    ext i
    simp [div_eq_inv_mul, mul_add]
  rw [e, H _ _ (lt_of_mul_lt_mul_left (a := ((N : ℝ) ^ k) ^ 2) (by linarith) (by positivity))]
  exact mul_ne_zero (by positivity) (right_ne_zero_of_mul hx)

end MainClauses.AnabelianReciprocity.ProP.Reduction.IsFlat
