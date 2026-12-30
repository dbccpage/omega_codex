import Mathlib

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Js
open Filter Topology
noncomputable section

theorem tendsto_zpow_sub_one_div_sub_one {CC : Type} [NontriviallyNormedField CC] (w : ℤ) :
    Tendsto (fun x : CC => (x - 1)⁻¹ * (x ^ w - 1)) (𝓝[≠] 1) (𝓝 (w : CC)) := by
  have hd : HasDerivAt (fun x : CC => x ^ w) ((w : CC) * (1 : CC) ^ (w - 1)) 1 :=
    hasDerivAt_zpow w 1 (Or.inl one_ne_zero)
  rw [one_zpow, mul_one] at hd
  have h := hd.tendsto_slope
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [slope_def_field, one_zpow]
  rw [div_eq_inv_mul]

theorem tendsto_difference_quotient_of_near_identity {α : Type} {CC : Type} [NontriviallyNormedField CC] {κ : Type} [Fintype κ] {F : Filter α}
    (χ : α → CC) (s : α → κ → CC) (B : α → κ → κ → CC) (lam : κ → CC) (A : κ → κ → CC) (w : ℤ)
    (hχ : Tendsto χ F (𝓝 1)) (hχ1 : ∀ᶠ a in F, χ a ≠ 1) (hs : ∀ a t, ‖s a t‖ = ‖lam t‖)
    (hB : ∀ t t', Tendsto (fun a => B a t t') F (𝓝 (A t t')))
    (hid : ∀ᶠ a in F, ∀ t, χ a ^ w * lam t = s a t + (χ a - 1) * ∑ t', B a t t' * s a t') (t : κ) :
    Tendsto (fun a => (χ a - 1)⁻¹ * (s a t - lam t)) F (𝓝 ((w : CC) * lam t - ∑ t', A t t' * lam t')) := by
  have hχw : Tendsto χ F (𝓝[≠] 1) := tendsto_nhdsWithin_iff.2 ⟨hχ, hχ1⟩
  have hq := (tendsto_zpow_sub_one_div_sub_one (CC := CC) w).comp hχw
  have hs1 : ∀ t, Tendsto (fun a => s a t) F (𝓝 (lam t)) := by
    intro t
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : Tendsto (fun a => ‖χ a - 1‖ * (‖(χ a - 1)⁻¹ * (χ a ^ w - 1)‖ * ‖lam t‖ +
        ∑ t', ‖B a t t'‖ * ‖lam t'‖)) F (𝓝 (‖(1 : CC) - 1‖ * (‖(w : CC)‖ * ‖lam t‖ +
        ∑ t', ‖A t t'‖ * ‖lam t'‖))) :=
      ((hχ.sub_const 1).norm).mul (((hq.norm).mul_const _).add
        (tendsto_finsetSum _ fun t' _ => ((hB t t').norm).mul_const _))
    rw [sub_self, norm_zero, zero_mul] at hb
    refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) ?_ hb
    filter_upwards [hid, hχ1] with a ha ha1
    have hne : χ a - 1 ≠ 0 := sub_ne_zero.2 ha1
    have e : s a t - lam t = (χ a - 1) * ((χ a - 1)⁻¹ * (χ a ^ w - 1) * lam t -
        ∑ t', B a t t' * s a t') := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      linear_combination (-1 : CC) * ha t
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq (norm_mul _ _)) ?_)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun t' _ => ?_))
    rw [norm_mul, hs]
  have hlim : Tendsto (fun a => (χ a - 1)⁻¹ * (χ a ^ w - 1) * lam t - ∑ t', B a t t' * s a t') F
      (𝓝 ((w : CC) * lam t - ∑ t', A t t' * lam t')) :=
    (hq.mul_const _).sub (tendsto_finsetSum _ fun t' _ => (hB t t').mul (hs1 t'))
  refine hlim.congr' ?_
  filter_upwards [hid, hχ1] with a ha ha1
  have hne : χ a - 1 ≠ 0 := sub_ne_zero.2 ha1
  have e : s a t - lam t = (χ a - 1) * ((χ a - 1)⁻¹ * (χ a ^ w - 1) * lam t -
      ∑ t', B a t t' * s a t') := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    linear_combination (-1 : CC) * ha t
  rw [e, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Js
