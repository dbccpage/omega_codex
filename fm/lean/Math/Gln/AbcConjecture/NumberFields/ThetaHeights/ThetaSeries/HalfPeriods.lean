module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Nonvanishing
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.RiemannRelation
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Derivatives

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

theorem exists_thetaMoment_half_ne_zero {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (a : Fin g → ℝ)
    (z : Fin g → ℂ) : ∃ α β : Fin g → Fin 2,
      thetaMoment 0 τ (fun j => a j + ((α j : ℕ) : ℝ) / 2) (fun j => z j + ((β j : ℕ) : ℂ) / 2) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  set b : Fin g → ℝ := fun j => 2 * a j with hb
  have hprod : ∀ w : Fin g → ℂ,
      thetaMoment 0 τ b (fun j => 2 * z j - 3 * w j) * thetaMoment 0 τ 0 w ^ 3 = 0 := by
    intro w
    have hR := thetaProduct_eq_sum hτ ![b, 0, 0, 0] ![fun j => 2 * z j - 3 * w j, w, w, w]
    have hzero : ∀ α β : Fin g → Fin 2,
        thetaProduct 0 τ (riemannShift ![b, 0, 0, 0] α)
          (riemannArgument ![fun j => 2 * z j - 3 * w j, w, w, w] β) = 0 := by
      intro α β
      refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
      have h1 : riemannShift ![b, 0, 0, 0] α 0 = fun j => a j + ((α j : ℕ) : ℝ) / 2 := by
        funext j
        simp [riemannShift, riemannMatrix, Fin.sum_univ_four, hb]
      have h2 : riemannArgument ![fun j => 2 * z j - 3 * w j, w, w, w] β 0 =
          fun j => z j + ((β j : ℕ) : ℂ) / 2 := by
        funext j
        simp [riemannArgument, riemannMatrix, Fin.sum_univ_four]
        ring
      simp only [Pi.zero_apply]
      rw [h1, h2]
      exact hcon α β
    simp only [hzero, mul_zero, Finset.sum_const_zero] at hR
    rw [thetaProduct, Fin.prod_univ_four] at hR
    rw [← hR]
    change _ = thetaMoment 0 τ b (fun j => 2 * z j - 3 * w j) * thetaMoment 0 τ 0 w *
      thetaMoment 0 τ 0 w * thetaMoment 0 τ 0 w
    ring
  obtain ⟨w₁, hw₁⟩ := exists_thetaMoment_ne_zero hτ
  set zp : Fin g → ℂ := w₁ - τ *ᵥ fun j => (b j : ℂ) with hzp
  have hzp_ne : thetaMoment 0 τ b zp ≠ 0 := by
    have h := thetaMoment_zero_add_mulVec hτ.1 0 b zp
    rw [zero_add, hzp, sub_add_cancel] at h
    rw [hzp, h]
    exact mul_ne_zero (Complex.exp_ne_zero _) hw₁
  set w₀ : Fin g → ℂ := fun j => (2 * z j - zp j) / 3 with hw₀
  set u : Fin g → ℂ := w₁ - w₀ with hu
  set v : Fin g → ℂ := fun j => -3 * u j with hv
  have harg : ∀ t : ℂ, (fun j => 2 * z j - 3 * (w₀ + t • u) j) = zp + t • v := by
    intro t
    funext j
    simp only [hw₀, hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => thetaMoment 0 τ b (zp + t • v)) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      (hasDerivAt_thetaMoment_line 0 hτ b zp v t).differentiableAt
  have hh : AnalyticOnNhd ℂ (fun t : ℂ => thetaMoment 0 τ 0 (w₀ + t • u) ^ 3) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      ((hasDerivAt_thetaMoment_line 0 hτ 0 w₀ u t).differentiableAt).pow 3
  have hfh : ∀ t ∈ (Set.univ : Set ℂ),
      thetaMoment 0 τ b (zp + t • v) * thetaMoment 0 τ 0 (w₀ + t • u) ^ 3 = 0 := by
    intro t _
    rw [← harg t]
    exact hprod _
  rcases hf.eq_zero_or_eq_zero_of_mul_eq_zero hh hfh isPreconnected_univ with h | h
  · have h0 := h 0 (Set.mem_univ _)
    rw [zero_smul, add_zero] at h0
    exact hzp_ne h0
  · have h1 := h 1 (Set.mem_univ _)
    rw [one_smul, hu, add_sub_cancel] at h1
    exact hw₁ (pow_eq_zero_iff (by norm_num) |>.mp h1)

theorem exists_transversalProduct_ne_zero {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : ∃ σ : Characteristic g 2 → Characteristic g M,
      IsTransversal σ ∧ transversalProduct M τ σ ≠ 0 := by
  obtain ⟨N, rfl⟩ := h4
  have hN : 0 < N := by omega
  have hex : ∀ s : Characteristic g 2, ∃ α β : Fin g → Fin 2,
      thetaMoment 0 τ (fun j => ((s.1 j : ℕ) : ℝ) / 4 + ((α j : ℕ) : ℝ) / 2)
        (fun j => ((s.2 j : ℕ) : ℂ) / 4 + ((β j : ℕ) : ℂ) / 2) ≠ 0 :=
    fun s => exists_thetaMoment_half_ne_zero hτ (fun j => ((s.1 j : ℕ) : ℝ) / 4)
      (fun j => ((s.2 j : ℕ) : ℂ) / 4)
  choose α β hαβ using hex
  have hlt : ∀ x y : Fin 2, (x : ℕ) * N + (y : ℕ) * (2 * N) < 4 * N := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    have hy : (y : ℕ) ≤ 1 := by omega
    nlinarith
  have hmod : ∀ x y : Fin 2, ((x : ℕ) * N + (y : ℕ) * (2 * N)) % (4 * N / 2) = (x : ℕ) * (4 * N / 4) := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    rw [show 4 * N / 2 = 2 * N by omega, show 4 * N / 4 = N by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by nlinarith)
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨fun s => (fun j => ⟨(s.1 j : ℕ) * N + (α s j : ℕ) * (2 * N), hlt _ _⟩,
    fun j => ⟨(s.2 j : ℕ) * N + (β s j : ℕ) * (2 * N), hlt _ _⟩), fun s j => ⟨hmod _ _, hmod _ _⟩, ?_⟩
  rw [transversalProduct, Finset.prod_ne_zero_iff]
  intro s _
  rw [thetaConstant, thetaFunction_eq_levelMoment, levelMoment]
  convert hαβ s using 2
  · funext j
    push_cast
    field_simp
    ring
  · funext j
    simp only [Pi.zero_apply, zero_add]
    push_cast
    field_simp
    ring

end AbcNumberFields.ThetaHeights
