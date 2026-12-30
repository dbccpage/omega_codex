import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.LocalClassFieldTheory
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.depthResZ

theorem nat_norm_le (y : LocalCorrespondence.LF) (d : ℕ) : ‖(d : y.K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one y.K d

theorem norm_add_add_le_one (y : LocalCorrespondence.LF) {a b c : y.K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖a + b + c‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)) hc)

theorem pow_exp (y : LocalCorrespondence.LF) (x : y.K) (hx : ‖x‖ ≤ 1) (d : ℕ) :
    ∃ r : y.K, ‖r‖ ≤ 1 ∧ (1 + x) ^ d = 1 + d * x + x ^ 2 * r := by
  induction d with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨r, hr, he⟩ := ih
    refine ⟨d + r + r * x, norm_add_add_le_one y (nat_norm_le y d) hr ?_, ?_⟩
    · rw [norm_mul]; exact mul_le_one₀ hr (norm_nonneg _) hx
    · rw [pow_succ, he]; push_cast; ring

theorem pow_approx (y : LocalCorrespondence.LF) (ϖ : y.Kˣ) (hϖ : ‖(ϖ : y.K)‖ ≤ 1) (d D e : ℕ) (hd : ‖(ϖ : y.K) ^ D‖ ≤ ‖(d : y.K)‖)
    (he : 2 * D + 2 ≤ e) (c : y.K) (hc : ArtinGalois.EllipticPrimeRank.Congr y ϖ (e - 1) c) :
    ∃ u : y.K, ArtinGalois.EllipticPrimeRank.Congr y ϖ (e - 1 - D) u ∧ ‖u ^ d - c‖ ≤ ‖(ϖ : y.K) ^ e‖ := by
  unfold ArtinGalois.EllipticPrimeRank.Congr at *
  have hϖ0 : (ϖ : y.K) ≠ 0 := ϖ.ne_zero
  have hn0 : 0 < ‖(ϖ : y.K)‖ := norm_pos_iff.2 hϖ0
  have hdpos : 0 < ‖(d : y.K)‖ := lt_of_lt_of_le (by rw [norm_pow]; exact pow_pos hn0 D) hd
  have hd0 : (d : y.K) ≠ 0 := norm_pos_iff.1 hdpos
  set x : y.K := (c - 1) / d with hxdef
  have hxle : ‖x‖ ≤ ‖(ϖ : y.K) ^ (e - 1 - D)‖ := by
    rw [hxdef, norm_div, div_le_iff₀ hdpos]
    calc ‖c - 1‖ ≤ ‖(ϖ : y.K) ^ (e - 1)‖ := hc
      _ = ‖(ϖ : y.K) ^ (e - 1 - D)‖ * ‖(ϖ : y.K) ^ D‖ := by
          rw [← norm_mul, ← pow_add]; congr 2; omega
      _ ≤ ‖(ϖ : y.K) ^ (e - 1 - D)‖ * ‖(d : y.K)‖ := by gcongr
  have hx1 : ‖x‖ ≤ 1 := hxle.trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hϖ)
  obtain ⟨r, hr, hpow⟩ := pow_exp y x hx1 d
  refine ⟨1 + x, ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact hxle
  · have hdx : (d : y.K) * x = c - 1 := by rw [hxdef]; field_simp
    rw [hpow, hdx, show 1 + (c - 1) + x ^ 2 * r - c = x ^ 2 * r by ring, norm_mul, norm_pow]
    calc ‖x‖ ^ 2 * ‖r‖ ≤ ‖x‖ ^ 2 * 1 := by gcongr
      _ = ‖x‖ ^ 2 := mul_one _
      _ ≤ ‖(ϖ : y.K) ^ (e - 1 - D)‖ ^ 2 := by gcongr
      _ ≤ ‖(ϖ : y.K) ^ e‖ := by
          rw [← norm_pow, ← pow_mul, norm_pow, norm_pow]
          exact pow_le_pow_of_le_one (norm_nonneg _) hϖ (by omega)

end ArtinGaloisProofs.depthResZ
