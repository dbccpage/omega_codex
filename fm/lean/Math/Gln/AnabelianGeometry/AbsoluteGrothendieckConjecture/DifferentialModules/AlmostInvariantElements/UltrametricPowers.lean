import Mathlib

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

section
variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem inv_add_le (x y : F) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y

theorem inv_sub_le (x y : F) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem inv_sum_le {ι : Type*} (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem inv_pow_sub_le {a b : F} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (N : ℕ) :
    ‖a ^ N - b ^ N‖ ≤ ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have h1 : ‖∑ i ∈ Finset.range N, a ^ i * b ^ (N - 1 - i)‖ ≤ 1 :=
    inv_sum_le _ _ zero_le_one fun i _ => by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (by positivity) (pow_le_one₀ (norm_nonneg _) hb)
  calc _ ≤ 1 * ‖a - b‖ := by gcongr
    _ = _ := one_mul _

theorem inv_choose_le {p : ℕ} (hp : p.Prime) (hpn : ‖(p : F)‖ ≤ (p : ℝ)⁻¹) {k : ℕ} (hk : k ≠ 0)
    (hkp : k < p) : ‖((p.choose k : ℕ) : F)‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := hp.dvd_choose_self hk hkp
  rw [hc, Nat.cast_mul, norm_mul]
  calc _ ≤ (p : ℝ)⁻¹ * 1 := by
        gcongr
        exact IsUltrametricDist.norm_natCast_le_one F c
    _ = _ := mul_one _

theorem norm_add_pow_prime_sub_frobenius_le {p : ℕ} (hp : p.Prime) (hpn : ‖(p : F)‖ ≤ (p : ℝ)⁻¹) {a b : F} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ‖(a + b) ^ p - a ^ p - b ^ p‖ ≤ (p : ℝ)⁻¹ := by
  classical
  have hsplit : a ^ p + b ^ p = ∑ m ∈ Finset.range (p + 1),
      ((if m = p then a ^ p else 0) + (if m = 0 then b ^ p else 0)) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hpos : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  rw [sub_sub, hsplit, add_pow, ← Finset.sum_sub_distrib]
  refine inv_sum_le _ _ hpos fun m hm => ?_
  have hm' : m ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  by_cases h1 : m = p
  · subst h1
    have h0 : m ≠ 0 := hp.ne_zero
    simp [h0]
  by_cases h2 : m = 0
  · subst h2
    simp [h1]
  rw [if_neg h1, if_neg h2, add_zero, sub_zero, norm_mul, norm_mul, norm_pow, norm_pow]
  have hc := inv_choose_le hp hpn h2 (lt_of_le_of_ne hm' h1)
  calc ‖a‖ ^ m * ‖b‖ ^ (p - m) * ‖((p.choose m : ℕ) : F)‖ ≤ 1 * 1 * (p : ℝ)⁻¹ := by
        gcongr
        · exact pow_le_one₀ (norm_nonneg _) ha
        · exact pow_le_one₀ (norm_nonneg _) hb
    _ = _ := by ring

theorem inv_frob {p : ℕ} (hp : p.Prime) (hpn : ‖(p : F)‖ ≤ (p : ℝ)⁻¹) (e : ℕ) {a b : F}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖(a + b) ^ p ^ e - a ^ p ^ e - b ^ p ^ e‖ ≤ (p : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  induction e with
  | zero => simp [hpos]
  | succ e ih =>
    have hA : ‖a ^ p ^ e‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
    have hB : ‖b ^ p ^ e‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
    have hab : ‖a + b‖ ≤ 1 := (inv_add_le a b).trans (max_le ha hb)
    have hu : ‖(a + b) ^ p ^ e‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hab
    have hAB : ‖a ^ p ^ e + b ^ p ^ e‖ ≤ 1 := (inv_add_le _ _).trans (max_le hA hB)
    have e1 : (a + b) ^ p ^ (e + 1) - a ^ p ^ (e + 1) - b ^ p ^ (e + 1) =
        (((a + b) ^ p ^ e) ^ p - (a ^ p ^ e + b ^ p ^ e) ^ p) +
        ((a ^ p ^ e + b ^ p ^ e) ^ p - (a ^ p ^ e) ^ p - (b ^ p ^ e) ^ p) := by
      rw [pow_succ, pow_mul, pow_mul, pow_mul]; ring
    rw [e1]
    refine (inv_add_le _ _).trans (max_le ?_ (norm_add_pow_prime_sub_frobenius_le hp hpn hA hB))
    refine (inv_pow_sub_le hu hAB p).trans ?_
    rw [show (a + b) ^ p ^ e - (a ^ p ^ e + b ^ p ^ e) = (a + b) ^ p ^ e - a ^ p ^ e - b ^ p ^ e by ring]
    exact ih

theorem inv_root {p : ℕ} (hp : p.Prime) (hpn : ‖(p : F)‖ ≤ (p : ℝ)⁻¹) (e : ℕ) {a c : F}
    (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖a - c‖ ^ p ^ e ≤ max (p : ℝ)⁻¹ ‖a ^ p ^ e - c ^ p ^ e‖ := by
  have hac : ‖a - c‖ ≤ 1 := (inv_sub_le a c).trans (max_le ha hc)
  have h := inv_frob hp hpn e hac hc
  rw [sub_add_cancel] at h
  have e1 : (a - c) ^ p ^ e = (a ^ p ^ e - c ^ p ^ e) - (a ^ p ^ e - (a - c) ^ p ^ e - c ^ p ^ e) := by ring
  rw [← norm_pow, e1]
  refine (inv_sub_le _ _).trans (max_le (le_max_right _ _) (h.trans (le_max_left _ _)))

theorem inv_rootle {p : ℕ} (hp : p.Prime) (hpn : ‖(p : F)‖ ≤ (p : ℝ)⁻¹) (e : ℕ) {a c : F}
    (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖a ^ p ^ e - c ^ p ^ e‖ ≤ max (p : ℝ)⁻¹ (‖a - c‖ ^ p ^ e) := by
  have hac : ‖a - c‖ ≤ 1 := (inv_sub_le a c).trans (max_le ha hc)
  have h := inv_frob hp hpn e hac hc
  rw [sub_add_cancel] at h
  have e1 : a ^ p ^ e - c ^ p ^ e = (a - c) ^ p ^ e + (a ^ p ^ e - (a - c) ^ p ^ e - c ^ p ^ e) := by ring
  rw [e1, ← norm_pow]
  refine (inv_add_le _ _).trans (max_le (le_max_right _ _) (h.trans (le_max_left _ _)))

theorem inv_perturb {p : ℕ} (hp : p.Prime) (hpn : ‖(p : F)‖ ≤ (p : ℝ)⁻¹) (e : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ^ p ^ e ≤ (p : ℝ)⁻¹) {y y' g : F} (hy : ‖y‖ ≤ 1) (hy' : ‖y'‖ ≤ 1)
    (hyy : ‖y - y'‖ ≤ ε) (hg : ‖y ^ p ^ e - g‖ ≤ (p : ℝ)⁻¹) : ‖y' ^ p ^ e - g‖ ≤ (p : ℝ)⁻¹ := by
  have h1 := inv_rootle hp hpn e hy' hy
  have h2 : ‖y' - y‖ ^ p ^ e ≤ (p : ℝ)⁻¹ := by
    rw [norm_sub_rev]
    exact (pow_le_pow_left₀ (norm_nonneg _) hyy _).trans hε
  have e1 : y' ^ p ^ e - g = (y' ^ p ^ e - y ^ p ^ e) + (y ^ p ^ e - g) := by ring
  rw [e1]
  exact (inv_add_le _ _).trans (max_le (h1.trans (max_le le_rfl h2)) hg)

theorem inv_raise {p : ℕ} {y g : F} {N : ℕ} (hy : ‖y‖ ≤ 1) (hg : ‖y ^ N - g‖ ≤ (p : ℝ)⁻¹)
    (hp1 : (p : ℝ)⁻¹ ≤ 1) (M : ℕ) : ‖(y ^ N) ^ M - g ^ M‖ ≤ (p : ℝ)⁻¹ := by
  have hyN : ‖y ^ N‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
  have hgl : ‖g‖ ≤ 1 := by
    have : g = y ^ N - (y ^ N - g) := by ring
    rw [this]; exact (inv_sub_le _ _).trans (max_le hyN (hg.trans hp1))
  exact (inv_pow_sub_le hyN hgl M).trans hg

end

end
end AbsoluteGrothendieck.DifferentialModuleFamily
