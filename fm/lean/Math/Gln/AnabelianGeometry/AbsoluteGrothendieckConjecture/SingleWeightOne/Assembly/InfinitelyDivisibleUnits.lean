import Mathlib

namespace AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly

open MvPowerSeries

noncomputable section

theorem one_add_pow_eq_add_sq_mul {σ K : Type*} [CommRing K] (w : MvPowerSeries σ K) (N : ℕ) :
    ∃ F : MvPowerSeries σ K, (1 + w) ^ N = 1 + C (N : K) * w + w ^ 2 * F := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨C (N : K) + F + w * F, ?_⟩
    rw [pow_succ, hF, Nat.cast_succ, map_add, map_one]
    ring

theorem eq_one_of_forall_integral_pow_prime_pow {σ K : Type*} [NormedField K] [CharZero K] {p : ℕ} (hp1 : 1 < p)
    (hpn : ‖(p : K)‖ = (p : ℝ)⁻¹) (u : MvPowerSeries σ K)
    (hu : ∀ k : ℕ, ∃ w : MvPowerSeries σ K, constantCoeff w = 0 ∧ (∀ I, ‖coeff I w‖ ≤ 1) ∧
      u = (1 + w) ^ (p ^ k)) : u = 1 := by
  have hp1' : (1 : ℝ) < p := by exact_mod_cast hp1
  have hpi0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hpi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1'
  have step : ∀ (d : ℕ), (∀ J : σ →₀ ℕ, Finsupp.degree J < d → coeff J (u - 1) = 0) →
      ∀ I : σ →₀ ℕ, Finsupp.degree I = d → ∀ k : ℕ, ‖coeff I (u - 1)‖ ≤ (p : ℝ)⁻¹ ^ k := by
    intro d hlow I hI k
    obtain ⟨w, hw0, hwi, hu⟩ := hu k
    obtain ⟨F, hF⟩ := one_add_pow_eq_add_sq_mul w (p ^ k)
    have hN : ((p ^ k : ℕ) : K) ≠ 0 := by
      exact_mod_cast (pow_pos (by omega : 0 < p) k).ne'
    have hu1 : u - 1 = C ((p ^ k : ℕ) : K) * w + w ^ 2 * F := by
      rw [hu, hF]; ring
    have hw1 : (1 : ℕ∞) ≤ w.order := by
      rw [MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]; exact hw0
    have hsq : w.order + w.order ≤ (w ^ 2 * F).order := by
      calc w.order + w.order ≤ (w ^ 2).order := by
            rw [pow_two]; exact MvPowerSeries.le_order_mul
        _ ≤ (w ^ 2).order + F.order := le_self_add
        _ ≤ (w ^ 2 * F).order := MvPowerSeries.le_order_mul
    have hwlow : (d : ℕ∞) ≤ w.order := by
      by_contra hcon
      rw [not_le] at hcon
      have hne : w ≠ 0 := by
        intro h0; rw [h0, MvPowerSeries.order_zero] at hcon; exact absurd hcon (not_lt.mpr le_top)
      obtain ⟨J, hJ, hJd⟩ := MvPowerSeries.exists_coeff_ne_zero_and_order
        (MvPowerSeries.ne_zero_iff_order_finite.mp hne)
      have hJlt : Finsupp.degree J < d := by
        have : ((Finsupp.degree J : ℕ) : ℕ∞) < d := hJd ▸ hcon
        exact_mod_cast this
      have hsmall : coeff J (w ^ 2 * F) = 0 := by
        refine MvPowerSeries.coeff_of_lt_order ?_
        refine lt_of_lt_of_le ?_ hsq
        rw [hJd]
        have hfin : w.order ≠ ⊤ := by rw [Ne, MvPowerSeries.order_eq_top_iff]; exact hne
        lift w.order to ℕ using hfin with m hm
        have h1 : (1 : ℕ∞) ≤ (m : ℕ∞) := hm ▸ hw1
        have h1' : 1 ≤ m := by exact_mod_cast h1
        exact_mod_cast (by omega : m < m + m)
      have := hlow J hJlt
      rw [hu1, map_add, coeff_C_mul, hsmall, add_zero] at this
      exact hJ ((mul_eq_zero.mp this).resolve_left hN)
    have hsmall : coeff I (w ^ 2 * F) = 0 := by
      refine MvPowerSeries.coeff_of_lt_order ?_
      refine lt_of_lt_of_le ?_ hsq
      rw [hI]
      calc ((d : ℕ) : ℕ∞) < (d : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self d
        _ ≤ w.order + w.order := add_le_add hwlow hw1
    rw [hu1, map_add, coeff_C_mul, hsmall, add_zero, norm_mul]
    have hNn : ‖((p ^ k : ℕ) : K)‖ = (p : ℝ)⁻¹ ^ k := by
      rw [Nat.cast_pow, norm_pow, hpn]
    rw [hNn]
    calc (p : ℝ)⁻¹ ^ k * ‖coeff I w‖ ≤ (p : ℝ)⁻¹ ^ k * 1 :=
          mul_le_mul_of_nonneg_left (hwi I) (pow_nonneg hpi0.le k)
      _ = (p : ℝ)⁻¹ ^ k := mul_one _
  have hall : ∀ d : ℕ, ∀ I : σ →₀ ℕ, Finsupp.degree I = d → coeff I (u - 1) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro I hI
      have hb := step d (fun J hJ => ih (Finsupp.degree J) hJ J rfl) I hI
      by_contra hne
      have hpos : 0 < ‖coeff I (u - 1)‖ := norm_pos_iff.mpr hne
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hpi1
      exact absurd (hb k) (not_le.mpr hk)
  have : u - 1 = 0 := by
    ext I
    rw [hall (Finsupp.degree I) I rfl, map_zero]
  exact sub_eq_zero.mp this

end

end AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly
