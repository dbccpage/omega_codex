import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits

namespace AbsoluteGrothendieck.SecondMomentDistributions.U
open Finset
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem u_p_gt_one : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem u_p_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos

theorem u_inv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ u_p_gt_one

theorem invPrimePow_eq_inv_pow (n : ℕ) : InvPrimePow₂ p n = ((p : ℝ) ^ n)⁻¹ := by
  simp [InvPrimePow₂, zpow_neg]

theorem u_p2_eq : (p : ℝ) ^ (-2 : ℤ) = ((p : ℝ) ^ 2)⁻¹ := by
  rw [zpow_neg]; norm_cast

theorem u_p2_lt_inv : (p : ℝ) ^ (-2 : ℤ) < (p : ℝ)⁻¹ := by
  rw [u_p2_eq]
  have h1 := u_p_gt_one (p := p)
  have h0 := u_p_pos (p := p)
  rw [inv_lt_inv₀ (by positivity) h0]
  nlinarith

theorem u_mem_U2 {u : ℤ_[p]} : u ∈ U2 p ↔ ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ) := Iff.rfl

theorem u_U2_le {u : ℤ_[p]} (hu : u ∈ U2 p) : ‖u - 1‖ ≤ ((p : ℝ) ^ 2)⁻¹ := by
  rw [← u_p2_eq]; exact hu

theorem u_norm_le_of_dvd {a b : ℤ_[p]} (h : a ∣ b) : ‖b‖ ≤ ‖a‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)

theorem u_norm_pow_sub_one_le (u : ℤ_[p]) (i : ℕ) : ‖u ^ i - 1‖ ≤ ‖u - 1‖ := by
  apply u_norm_le_of_dvd
  simpa [one_pow] using sub_dvd_pow_sub_pow u 1 i

theorem u_geom (u : ℤ_[p]) (t : ℕ) :
    ‖(∑ i ∈ range t, u ^ i) - (t : ℤ_[p])‖ ≤ ‖u - 1‖ := by
  have : (∑ i ∈ range t, u ^ i) - (t : ℤ_[p]) = ∑ i ∈ range t, (u ^ i - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [this]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    (fun i _ => u_norm_pow_sub_one_le u i)

theorem u_pow_sub_one_eq (u : ℤ_[p]) (t : ℕ) :
    u ^ t - 1 = (u - 1) * ∑ i ∈ range t, u ^ i := (mul_geom_sum u t).symm

theorem u_U2_pow {u : ℤ_[p]} (hu : u ∈ U2 p) (t : ℕ) : u ^ t ∈ U2 p :=
  (u_norm_pow_sub_one_le u t).trans hu

theorem u_U2_mul {u v : ℤ_[p]} (hu : u ∈ U2 p) (hv : v ∈ U2 p) : u * v ∈ U2 p := by
  have e : u * v - 1 = u * (v - 1) + (u - 1) := by ring
  show ‖u * v - 1‖ ≤ _
  rw [e]
  refine (PadicInt.nonarchimedean _ _).trans (max_le ?_ hu)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one u)).trans hv

theorem u_norm_pow_p {u : ℤ_[p]} (hu : u ∈ U2 p) : ‖u ^ p - 1‖ = (p : ℝ)⁻¹ * ‖u - 1‖ := by
  rw [u_pow_sub_one_eq, norm_mul, mul_comm]
  congr 1
  have hlt : ‖(∑ i ∈ range p, u ^ i) - (p : ℤ_[p])‖ < ‖(p : ℤ_[p])‖ := by
    rw [PadicInt.norm_p]; exact ((u_geom u p).trans hu).trans_lt u_p2_lt_inv
  have h := PadicInt.norm_add_eq_max_of_ne hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, PadicInt.norm_p] at h
  exact h

theorem u_norm_pow_coprime {u : ℤ_[p]} (hu : u ∈ U2 p) {t : ℕ} (ht : p.Coprime t) :
    ‖u ^ t - 1‖ = ‖u - 1‖ := by
  rw [u_pow_sub_one_eq, norm_mul]
  have h1 : ‖(t : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 ht
  have hlt : ‖(∑ i ∈ range t, u ^ i) - (t : ℤ_[p])‖ < ‖(t : ℤ_[p])‖ := by
    rw [h1]; exact ((u_geom u t).trans hu).trans_lt (u_p2_lt_inv.trans u_inv_lt_one)
  have h := PadicInt.norm_add_eq_max_of_ne hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, h1] at h
  rw [h, mul_one]

theorem u_U1 {u : ℤ_[p]} (hu : u ∈ U2 p) (t : ℕ) :
    ‖u ^ t - 1‖ = ‖(t : ℤ_[p])‖ * ‖u - 1‖ := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases hdvd : p ∣ t
    · obtain ⟨t', rfl⟩ := hdvd
      rcases Nat.eq_zero_or_pos t' with h0 | hpos
      · subst h0; simp
      · have hlt : t' < p * t' := by nlinarith [hp.out.two_le]
        have ih' := ih t' hlt
        rw [mul_comm p t', pow_mul, u_norm_pow_p (u_U2_pow hu t'), ih']
        push_cast
        rw [norm_mul, PadicInt.norm_p]
        ring
    · have hc : p.Coprime t := (Nat.Prime.coprime_iff_not_dvd hp.out).2 hdvd
      rw [u_norm_pow_coprime hu hc, PadicInt.norm_natCast_eq_one_iff.2 hc, one_mul]

theorem u_norm_ppow_sub {u : ℤ_[p]} (hu : u ∈ U2 p) (n : ℕ) :
    ‖u ^ p ^ n - 1‖ = ((p : ℝ) ^ n)⁻¹ * ‖u - 1‖ := by
  rw [u_U1 hu, Nat.cast_pow, PadicInt.norm_p_pow, zpow_neg, zpow_natCast]

theorem u_norm_ppow_le {u : ℤ_[p]} (hu : u ∈ U2 p) (n : ℕ) :
    ‖u ^ p ^ n - 1‖ ≤ ((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ 2)⁻¹ := by
  rw [u_norm_ppow_sub hu]
  exact mul_le_mul_of_nonneg_left (u_U2_le hu) (by positivity)

variable (p) in
theorem u_U1_thm : U1_Cut p := fun _ hu t => u_U1 hu t

end
end AbsoluteGrothendieck.SecondMomentDistributions.U
