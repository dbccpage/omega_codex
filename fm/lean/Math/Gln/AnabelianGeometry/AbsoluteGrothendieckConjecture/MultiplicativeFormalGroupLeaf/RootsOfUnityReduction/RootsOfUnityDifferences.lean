import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MaximalUnramifiedNorm.Norm

noncomputable section

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Red

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem padicAlgCl_norm_natCast_of_not_dvd₂ {M : ℕ} (hpM : ¬ p ∣ M) : ‖(M : PadicAlgCl p)‖ = 1 := by
  have h1 : ‖(M : ℤ_[p])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hpM ?_)
    have h2 := (PadicInt.norm_int_lt_one_iff_dvd (p := p) (M : ℤ)).1 (by simpa using h)
    exact_mod_cast h2
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) M, norm_algebraMap', ← h1,
    PadicInt.norm_def, PadicInt.coe_natCast]

theorem padicAlgCl_norm_pow_sub_one_le {w : PadicAlgCl p} (hn : ‖w‖ = 1) (i : ℕ) :
    ‖w ^ i - 1‖ ≤ ‖w - 1‖ := by
  rw [← geom_sum_mul w i, norm_mul]
  have hs : ‖∑ j ∈ Finset.range i, w ^ j‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun j _ => by rw [norm_pow, hn, one_pow])
  calc _ ≤ 1 * ‖w - 1‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = ‖w - 1‖ := one_mul _

theorem norm_rootOfUnity_sub_one_eq_one₂ {M : ℕ} (hpM : ¬ p ∣ M) {w : PadicAlgCl p} (hw : w ^ M = 1)
    (hw1 : w ≠ 1) : ‖w - 1‖ = 1 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h => hpM (h ▸ dvd_zero p))
  have hn : ‖w‖ = 1 := norm_eq_one_of_mem_primeToPRootsOfUnity₂ ⟨M, hM, hpM, hw⟩
  have hle : ‖w - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [hn])
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hsum : ∑ i ∈ Finset.range M, w ^ i = 0 := by
    have h := geom_sum_mul w M
    rw [hw, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hw1)
  have h3 : ‖∑ i ∈ Finset.range M, (w ^ i - 1)‖ ≤ ‖w - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      (fun i _ => padicAlgCl_norm_pow_sub_one_le hn i)
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    zero_sub, norm_neg, padicAlgCl_norm_natCast_of_not_dvd₂ hpM] at h3
  exact lt_irrefl _ (h3.trans_lt hlt)

theorem norm_sub_rootsOfUnity_eq_one {M : ℕ} (hpM : ¬ p ∣ M) {u v : PadicAlgCl p} (hu : u ^ M = 1)
    (hv : v ^ M = 1) (huv : u ≠ v) : ‖u - v‖ = 1 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h => hpM (h ▸ dvd_zero p))
  have hv0 : v ≠ 0 := fun h => by rw [h, zero_pow hM.ne'] at hv; exact zero_ne_one hv
  have hvn : ‖v‖ = 1 := norm_eq_one_of_mem_primeToPRootsOfUnity₂ ⟨M, hM, hpM, hv⟩
  have e : u - v = (u * v⁻¹ - 1) * v := by field_simp
  rw [e, norm_mul, hvn, mul_one]
  refine norm_rootOfUnity_sub_one_eq_one₂ hpM (by rw [mul_pow, inv_pow, hu, hv, inv_one, mul_one]) ?_
  intro h
  exact huv (by rw [← mul_inv_eq_one₀ hv0, h])

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Red
