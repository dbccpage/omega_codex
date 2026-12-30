import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Frame.HighPower

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.C ProPGrothendieck.SO.F Multiplicative
open ProPGrothendieck.HyperbolicCurves (lg)
theorem fr_of : AffineActionFrame := by
  intro p _ Y τ s q u tp hs ht nq
  refine ⟨?_, hasMultiplier_line_generator_one tp, ?_, fun U o l h => ⟨(fr_op tp hs ht nq o).1 l h, ?_⟩⟩
  · obtain ⟨c, -, e, z⟩ := fr_q nq
    rw [e]
    exact (map_ne_zero _).2 fun c0 => tp.2.2.1 (z.1 c0)
  · rintro _ ⟨n, rfl⟩ O cr
    obtain ⟨j, N, g⟩ := (log_line_linear_on_characteristic_layer tp hs ht nq cr).2.2.2 (n : ℤ_[p])
    exact ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, N, by rw [show (fun x : ℤ => τ (ofAdd 1) ^ x) n = τ (ofAdd (n : ℤ_[p])) from line_generator_zpow n]; exact g⟩
  · rintro _ ⟨_, ⟨n, rfl⟩, r, c, i, j, -, kb, rt, rfl⟩ w
    have e : (fun x : ℤ => τ (ofAdd 1) ^ x) n = τ (ofAdd (n : ℤ_[p])) := line_generator_zpow n
    rw [e] at kb rt
    obtain ⟨a, ke, d, dU, ed⟩ := exists_high_pow_conj_line_eq_inner_mul_scaled tp hs nq o (n : ℤ_[p])
    have P0 : p ^ a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have := log_root_difference_eq_log_multiplier_mul (twisted_pair_pow tp hs.1 P0) (small_automorphism_pow hs _) ht (norm_unit_pow_sub_one_lt_one nq _) o ke dU (by rw [Units.val_pow_eq_pow_val]; exact ed) kb rt i j h w
    rw [log_pow_eq_nsmul_log hs o h, fr_lq nq, Pi.smul_apply, smul_eq_mul, mul_assoc] at this
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) this
end ProPGrothendieck.SO.A
