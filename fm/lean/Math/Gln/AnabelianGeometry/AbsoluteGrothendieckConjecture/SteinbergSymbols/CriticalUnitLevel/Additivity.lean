import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CriticalUnitLevel.ArtinSchreierMap
namespace AbsoluteGrothendieck.LocalSteinbergForms.FilB
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]
variable {ρ : ℝ} {e : ℕ} {ζ : K}

theorem norm_zeta_sub_one_pow_prime (B : Base p K ρ e ζ) : ‖(ζ - 1) ^ p‖ = ρ ^ (p * e) := by
  rw [norm_pow, B.zeta, ← pow_mul, mul_comm]

theorem norm_one_add_eq_one_of_norm_lt_one {z : K} (h : ‖z‖ < 1) : ‖1 + z‖ = 1 := by
  simpa using SteinbergSymbolBasics.norm_one_sub (x := -z) (by simpa using h)

theorem one_add_ne_zero_of_norm_lt_one {z : K} (h : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h0; have := norm_one_add_eq_one_of_norm_lt_one h; rw [h0, norm_zero] at this; exact zero_ne_one this

theorem norm_artinSchreierLift_add_sub_lt_one (B : Base p K ρ e ζ) {t t' : K} (ht : ‖t‖ ≤ 1) (ht' : ‖t'‖ ≤ 1) :
    ‖artinSchreierLift p ζ (t + t') - artinSchreierLift p ζ t - artinSchreierLift p ζ t'‖ < 1 := by
  have hp1 : 1 < p := hp.out.one_lt
  set l := ζ - 1
  have hl : ‖l‖ = ρ ^ e := B.zeta
  have hρe : ρ ^ e ≤ 1 := pow_le_one₀ B.pos.le B.lt.le
  have hLn := norm_zeta_sub_one_pow_prime B
  set F := artinSchreierLift p ζ t
  set F' := artinSchreierLift p ζ t'
  set F'' := artinSchreierLift p ζ (t + t')
  have hA : (1 + (l * t + l * t' + l * l * (t * t'))) ^ p = (1 + (l ^ p) * F) * (1 + (l ^ p) * F') := by
    rw [← one_add_mul_pow_eq_artinSchreierLift B, ← one_add_mul_pow_eq_artinSchreierLift B, ← mul_pow]; ring
  have hZ := one_add_mul_pow_eq_artinSchreierLift B (t + t')
  have key : l ^ p * (F'' - F - F') =
      ((1 + l * (t + t')) ^ p - (1 + (l * t + l * t' + l * l * (t * t'))) ^ p) + (l ^ p) ^ 2 * (F * F') := by
    rw [hA, hZ]; ring
  have hlt : ‖l * t‖ ≤ ρ ^ e := by
    rw [norm_mul, hl]; exact (mul_le_mul_of_nonneg_left ht (pow_pos B.pos e).le).trans (mul_one _).le
  have hlt' : ‖l * t'‖ ≤ ρ ^ e := by
    rw [norm_mul, hl]; exact (mul_le_mul_of_nonneg_left ht' (pow_pos B.pos e).le).trans (mul_one _).le
  have hll : ‖l * l * (t * t')‖ ≤ ρ ^ e * ρ ^ e := by
    rw [norm_mul, norm_mul, norm_mul, hl]
    have : ‖t‖ * ‖t'‖ ≤ 1 := mul_le_one₀ ht (norm_nonneg _) ht'
    nlinarith [pow_pos B.pos e]
  have hee : ρ ^ e * ρ ^ e ≤ ρ ^ e := by nlinarith [pow_pos B.pos e]
  have hb : ‖l * (t + t')‖ ≤ ρ ^ e := by rw [mul_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlt hlt')
  have ha : ‖l * t + l * t' + l * l * (t * t')‖ ≤ ρ ^ e :=
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlt hlt')) (hll.trans hee))
  have h1 := norm_one_add_pow_sub_one_add_pow_le (p := p) hρe hb ha
  rw [show l * (t + t') - (l * t + l * t' + l * l * (t * t')) = -(l * l * (t * t')) by ring, norm_neg,
    norm_natCast_prime_eq_pow_mul_pred B, ← pow_mul, mul_comm e, max_self] at h1
  have h2 : ‖(l ^ p) ^ 2 * (F * F')‖ ≤ ρ ^ (p * e) * ρ ^ (p * e) := by
    rw [norm_mul, norm_pow, hLn, norm_mul, sq]
    have : ‖F‖ * ‖F'‖ ≤ 1 := mul_le_one₀ (norm_artinSchreierLift_le_one B ht) (norm_nonneg _) (norm_artinSchreierLift_le_one B ht')
    nlinarith [pow_pos B.pos (p * e), mul_pos (pow_pos B.pos (p * e)) (pow_pos B.pos (p * e))]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  have he := B.e_pos
  have c1 : ρ ^ e * ρ ^ e * ρ ^ (q * e) < ρ ^ ((q + 1) * e) := by
    rw [← pow_add, ← pow_add]
    exact pow_lt_pow_right_of_lt_one₀ B.pos B.lt (by nlinarith)
  have c2 : ρ ^ ((q + 1) * e) * ρ ^ ((q + 1) * e) < ρ ^ ((q + 1) * e) := by
    have := pow_lt_one₀ B.pos.le B.lt (show (q + 1) * e ≠ 0 by positivity)
    nlinarith [pow_pos B.pos ((q + 1) * e)]
  have hmain : ‖l ^ (q + 1)‖ * ‖F'' - F - F'‖ < ‖l ^ (q + 1)‖ * 1 := by
    rw [← norm_mul, key, mul_one, hLn]
    refine ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h1.trans ?_) h2)).trans_lt (max_lt c1 c2)
    exact mul_le_mul_of_nonneg_right hll (pow_pos B.pos _).le
  exact lt_of_mul_lt_mul_left hmain (norm_nonneg _)

end
end AbsoluteGrothendieck.LocalSteinbergForms.FilB
