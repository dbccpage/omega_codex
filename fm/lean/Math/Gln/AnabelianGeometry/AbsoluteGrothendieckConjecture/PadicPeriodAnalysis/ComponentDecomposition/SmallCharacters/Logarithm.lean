import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters.ExponentialEstimates

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation Finset Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]

theorem exp_surj (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (F : Subfield Cp)
    (hF : IsClosed (F : Set Cp)) {w : Cp} (hwF : w ∈ F) (hw : ‖w - 1‖ ≤ invPrimeCubeRadius p) :
    ∃ L ∈ F, ‖L‖ ≤ ‖w - 1‖ ∧ normedFieldExpSeries L = w := by
  set ε := ‖w - 1‖ with hε
  set q : ℝ := (p : ℝ)⁻¹ with hq
  let xs : ℕ → Cp := fun j =>
    Nat.rec (motive := fun _ => Cp) 0 (fun _ x => x + (w * normedFieldExpSeries (-x) - 1)) j
  have hxs0 : xs 0 = 0 := rfl
  have hxsS : ∀ j, xs (j + 1) = xs j + (w * normedFieldExpSeries (-xs j) - 1) := fun j => rfl
  have hq0 : 0 < q := inv_prime_cast_real_pos
  have hq1 : q < 1 := inv_prime_cast_real_lt_one
  have hrq : invPrimeCubeRadius p ≤ q := invPrimeCubeRadius_le_q
  have hε0 : 0 ≤ ε := norm_nonneg _
  have hp1 := one_lt_prime_cast_real₅ (p := p)
  have hw1 : ‖w‖ ≤ 1 := by
    have h := ultrametric_norm_add_le_of_le₅ (a := w - 1) (b := 1) (r := 1) (hw.trans (hrq.trans hq1.le))
      (by simp)
    rwa [sub_add_cancel] at h
  have key : ∀ x η : Cp, ‖η‖ ≤ ε → w * normedFieldExpSeries (-x) - 1 = η → ‖x‖ ≤ invPrimeCubeRadius p →
      ‖w * normedFieldExpSeries (-(x + η)) - 1‖ ≤ q * ‖η‖ := by
    intro x η hη hdef hx
    have hηr : ‖η‖ ≤ invPrimeCubeRadius p := hη.trans hw
    have hnη : ‖-η‖ ≤ invPrimeCubeRadius p := by rwa [norm_neg]
    have hnx : ‖-x‖ ≤ invPrimeCubeRadius p := by rwa [norm_neg]
    have e1 : w * normedFieldExpSeries (-(x + η)) = (1 + η) * normedFieldExpSeries (-η) := by
      rw [neg_add, normedFieldExpSeries_add hpC (norm_lt_expConvergenceRadius_of_le hnx) (norm_lt_expConvergenceRadius_of_le hnη), ← mul_assoc,
        ← hdef]
      ring
    set R := normedFieldExpSeries (-η) - 1 - (-η) with hR
    have hRb : ‖R‖ ≤ ((p : ℝ) * ‖η‖) ^ 2 := by
      have h := exp_sub_one_sub_le hpC hnη
      rwa [norm_neg] at h
    have e2 : w * normedFieldExpSeries (-(x + η)) - 1 = R * (1 + η) - η * η := by
      rw [e1, hR]; ring
    have h1η : ‖1 + η‖ ≤ 1 := ultrametric_norm_add_le_of_le₅ (by simp) (hηr.trans (hrq.trans hq1.le))
    have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hp1.le
    have hn0 := norm_nonneg η
    rw [e2]
    calc ‖R * (1 + η) - η * η‖ ≤ ((p : ℝ) * ‖η‖) ^ 2 := by
          refine ultrametric_norm_sub_le_of_le₄ ?_ ?_
          · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) h1η).trans hRb
          · rw [norm_mul, mul_pow]
            nlinarith [mul_nonneg hn0 hn0]
      _ = ((p : ℝ) ^ 2 * ‖η‖) * ‖η‖ := by ring
      _ ≤ ((p : ℝ) ^ 2 * invPrimeCubeRadius p) * ‖η‖ := by
          refine mul_le_mul_of_nonneg_right ?_ hn0
          exact mul_le_mul_of_nonneg_left hηr (by positivity)
      _ = q * ‖η‖ := by
          congr 1
          have hpne : (p : ℝ) ≠ 0 := by positivity
          rw [hq]; unfold invPrimeCubeRadius
          field_simp
  have inv : ∀ j, ‖xs j‖ ≤ ε ∧ ‖w * normedFieldExpSeries (-xs j) - 1‖ ≤ ε * q ^ j ∧ xs j ∈ F := by
    intro j
    induction j with
    | zero =>
      refine ⟨by rw [hxs0, norm_zero]; exact hε0, ?_, by rw [hxs0]; exact zero_mem F⟩
      rw [hxs0, neg_zero, normedFieldExpSeries_zero, mul_one, pow_zero, mul_one]
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      set η := w * normedFieldExpSeries (-xs j) - 1 with hη
      have hηε : ‖η‖ ≤ ε := h2.trans (mul_le_of_le_one_right hε0 (pow_le_one₀ hq0.le hq1.le))
      have hxr : ‖xs j‖ ≤ invPrimeCubeRadius p := h1.trans hw
      rw [hxsS]
      refine ⟨ultrametric_norm_add_le_of_le₅ h1 hηε, ?_, ?_⟩
      · refine (key (xs j) η hηε rfl hxr).trans ?_
        calc q * ‖η‖ ≤ q * (ε * q ^ j) := mul_le_mul_of_nonneg_left h2 hq0.le
          _ = ε * q ^ (j + 1) := by ring
      · have hnx : ‖-xs j‖ ≤ invPrimeCubeRadius p := by rwa [norm_neg]
        exact add_mem h3 (sub_mem (mul_mem hwF (normedFieldExpSeries_mem_closed_subfield hpC F hF (norm_lt_expConvergenceRadius_of_le hnx)
          (neg_mem h3))) (one_mem F))
  have hu : ∀ j, dist (xs j) (xs (j + 1)) ≤ ε * q ^ j := by
    intro j
    rw [dist_eq_norm, hxsS, sub_add_cancel_left, norm_neg]
    exact (inv j).2.1
  have hcs : CauchySeq xs := cauchySeq_of_le_geometric q ε hq1 hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  have hLn : ‖L‖ ≤ ε := le_of_tendsto' hL.norm fun j => (inv j).1
  have hLF : L ∈ F := hF.mem_of_tendsto hL (Eventually.of_forall fun j => (inv j).2.2)
  have hLr : ‖-L‖ ≤ invPrimeCubeRadius p := by rw [norm_neg]; exact hLn.trans hw
  have hbound : ∀ j, ‖w * normedFieldExpSeries (-L) - 1‖ ≤ max (ε * q ^ j) ((p : ℝ) * ‖xs j - L‖) := by
    intro j
    have hxr : ‖-xs j‖ ≤ invPrimeCubeRadius p := by rw [norm_neg]; exact (inv j).1.trans hw
    rw [show w * normedFieldExpSeries (-L) - 1 = (w * normedFieldExpSeries (-xs j) - 1) +
      w * (normedFieldExpSeries (-L) - normedFieldExpSeries (-xs j)) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (inv j).2.1 ?_)
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw1).trans ?_
    refine (lipschitz_norm_normedFieldExpSeries_sub_le_prime_mul hpC hLr hxr).trans (le_of_eq ?_)
    rw [neg_sub_neg]
  have ht1 : Tendsto (fun j : ℕ => ε * q ^ j) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul ε
    rwa [mul_zero] at this
  have ht2 : Tendsto (fun j : ℕ => (p : ℝ) * ‖xs j - L‖) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hL).const_mul (p : ℝ)
    rwa [mul_zero] at this
  have ht := ht1.max ht2
  rw [max_self] at ht
  have h0 : ‖w * normedFieldExpSeries (-L) - 1‖ ≤ 0 := ge_of_tendsto' ht hbound
  have h1 : w * normedFieldExpSeries (-L) = 1 := sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  refine ⟨L, hLF, hLn, ?_⟩
  have hL' : ‖L‖ < expConvergenceRadius p := norm_lt_expConvergenceRadius_of_le (hLn.trans hw)
  calc normedFieldExpSeries L = normedFieldExpSeries L * (w * normedFieldExpSeries (-L)) := by rw [h1, mul_one]
    _ = w * (normedFieldExpSeries L * normedFieldExpSeries (-L)) := by ring
    _ = w := by rw [normedFieldExpSeries_mul_neg hpC hL', mul_one]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters
