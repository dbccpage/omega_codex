import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.LiftingAtP

variable {p : ℕ} [hp : Fact p.Prime]

theorem pow_p_congr (hp2 : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) (w : ℤ_[p]) :
    (p : ℤ_[p]) ^ (k + 2) ∣ (1 + (p : ℤ_[p]) ^ k * w) ^ p - 1 - (p : ℤ_[p]) ^ (k + 1) * w := by
  have h3 : 3 ≤ p := by have := hp.out.two_le; omega
  obtain ⟨n, hn⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  have hn1 : 1 ≤ n := by omega
  set z := (p : ℤ_[p]) ^ k * w with hz
  have hsum : (1 + z) ^ p = (∑ i ∈ Finset.range (n + 1), z ^ (i + 2) * (p.choose (i + 2) : ℤ_[p])) + (p : ℤ_[p]) * z + 1 := by
    rw [add_comm, add_pow, show Finset.range (p + 1) = Finset.range (n + 1 + 1 + 1) by rw [hn], Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, pow_one, Nat.choose_one_right, zero_add]
    ring
  rw [hsum, show (p : ℤ_[p]) ^ (k + 1) * w = (p : ℤ_[p]) * z by rw [hz, pow_succ]; ring]
  rw [show ∀ a b : ℤ_[p], a + b + 1 - 1 - b = a from fun a b => by ring]
  refine Finset.dvd_sum fun i hi => ?_
  have hi' : i < n + 1 := Finset.mem_range.1 hi
  have zpow : z ^ (i + 2) = (p : ℤ_[p]) ^ (k * (i + 2)) * w ^ (i + 2) := by rw [hz, mul_pow, ← pow_mul]
  rw [zpow]
  rcases Nat.lt_or_ge i n with h | h
  · have dc : (p : ℤ_[p]) ∣ (p.choose (i + 2) : ℤ_[p]) := by
      have := hp.out.dvd_choose_self (k := i + 2) (by omega) (by omega)
      exact Nat.cast_dvd_cast this
    have : (p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) ^ (k * (i + 2)) := pow_dvd_pow _ (by nlinarith)
    rw [pow_succ]
    exact mul_dvd_mul (dvd_mul_of_dvd_left this _) dc
  · have hi2 : i = n := by omega
    subst hi2
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by nlinarith)) _) _

theorem dvd_of_pow_p (hp2 : p ≠ 2) {ζ : ℤ_[p]} (h1 : (p : ℤ_[p]) ∣ ζ - 1) :
    ∀ b : ℕ, (p : ℤ_[p]) ^ (b + 1) ∣ ζ ^ p - 1 → (p : ℤ_[p]) ^ b ∣ ζ - 1
  | 0, _ => by simp
  | b + 1, h => by
    have ih := dvd_of_pow_p hp2 h1 b ((pow_dvd_pow _ (by omega)).trans h)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simpa using h1
    obtain ⟨w, hw⟩ := ih
    have e : ζ = 1 + (p : ℤ_[p]) ^ b * w := by rw [← hw]; ring
    have c := pow_p_congr hp2 hb w
    rw [← e] at c
    have d : (p : ℤ_[p]) ^ (b + 2) ∣ (p : ℤ_[p]) ^ (b + 1) * w := by
      have := dvd_sub h c
      rwa [show ζ ^ p - 1 - (ζ ^ p - 1 - (p : ℤ_[p]) ^ (b + 1) * w) = (p : ℤ_[p]) ^ (b + 1) * w by ring] at this
    have hp0 : (p : ℤ_[p]) ^ (b + 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
    rw [pow_succ (p : ℤ_[p]) (b + 1)] at d
    obtain ⟨r, hr⟩ := (mul_dvd_mul_iff_left hp0).1 d
    rw [hw, hr, show b + 1 = b + 1 from rfl, pow_succ]
    exact ⟨r, by ring⟩

theorem exists_pRoot (hp2 : p ≠ 2) {a : ℕ} (ha : 1 ≤ a) {u : ℤ_[p]} (hu : (p : ℤ_[p]) ^ (a + 1) ∣ u - 1) :
    ∃ w : ℤ_[p], (p : ℤ_[p]) ^ a ∣ w - 1 ∧ w ^ p = u := by
  obtain ⟨t, ht⟩ := hu
  set a0 : ℤ_[p] := 1 + (p : ℤ_[p]) ^ a * t with ha0
  have hF : (p : ℤ_[p]) ^ (a + 2) ∣ a0 ^ p - u := by
    have : a0 ^ p - u = a0 ^ p - 1 - (p : ℤ_[p]) ^ (a + 1) * t := by rw [← ht]; ring
    rw [this]; exact pow_p_congr hp2 ha t
  let F : Polynomial ℤ_[p] := Polynomial.X ^ p - Polynomial.C u
  have eF : Polynomial.aeval a0 F = a0 ^ p - u := by simp [F]
  have eF' : Polynomial.aeval a0 (Polynomial.derivative F) = (p : ℤ_[p]) * a0 ^ (p - 1) := by
    simp [F, Polynomial.derivative_X_pow]
  have pa : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ a * t := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have na0 : ‖a0‖ = 1 := by
    have lt : ‖(p : ℤ_[p]) ^ a * t‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).2 pa
    rw [ha0, PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact lt.ne'), norm_one]
    exact max_eq_left lt.le
  have n1 : ‖Polynomial.aeval a0 (Polynomial.derivative F)‖ = (p : ℝ)⁻¹ := by
    rw [eF', norm_mul, norm_pow, na0, one_pow, mul_one, PadicInt.norm_p]
  have n2 : ‖Polynomial.aeval a0 F‖ ≤ (p : ℝ) ^ (-((a + 2 : ℕ) : ℤ)) := by
    rw [eF]; exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2 hF)
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlt : ‖Polynomial.aeval a0 F‖ < ‖Polynomial.aeval a0 (Polynomial.derivative F)‖ ^ 2 := by
    rw [n1]
    refine n2.trans_lt ?_
    rw [← zpow_neg_one, ← zpow_natCast, ← zpow_mul]
    exact zpow_lt_zpow_right₀ p1 (by push_cast; omega)
  obtain ⟨z, hz, hza, -, -⟩ := hensels_lemma hlt
  have hzp : z ^ p = u := by simpa [F, sub_eq_zero] using hz
  have hz1 : (p : ℤ_[p]) ∣ z - 1 := by
    have : ‖z - a0‖ < 1 := hza.trans (by rw [n1]; exact inv_lt_one_of_one_lt₀ p1)
    have := (PadicInt.norm_lt_one_iff_dvd _).1 this
    rw [show z - 1 = (z - a0) + (p : ℤ_[p]) ^ a * t by rw [ha0]; ring]
    exact dvd_add this pa
  exact ⟨z, dvd_of_pow_p hp2 hz1 a (by rw [hzp]; exact ⟨t, ht⟩), hzp⟩

theorem one_add_pow_sub {R : Type} [CommRing R] (x : R) : ∀ k : ℕ, x ^ 2 ∣ (1 + x) ^ k - 1 - k * x
  | 0 => by simp
  | k + 1 => by
    obtain ⟨r, hr⟩ := one_add_pow_sub x k
    exact ⟨(1 + x) * r + k, by push_cast; linear_combination (1 + x) * hr⟩

theorem hom_eq_zero (hp2 : p ≠ 2) {G V : Type} [Group G] [AddCommGroup V] (e : G →* ℤ_[p]ˣ) {a : ℕ} (ha : 1 ≤ a)
    (inK : ∀ g, (p : ℤ_[p]) ^ a ∣ (e g : ℤ_[p]) - 1)
    (surj : ∀ u : ℤ_[p]ˣ, (p : ℤ_[p]) ^ a ∣ (u : ℤ_[p]) - 1 → ∃ g, e g = u)
    (hV : ∀ v : V, p • v = 0) (h : G → V) (hmul : ∀ g g', h (g * g') = h g + h g')
    (hN : ∀ g, e g = 1 → h g = 0) {σ : G} (hσ : (e σ : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ a) (h0 : h σ = 0) (g : G) : h g = 0 := by
  have h1 : h 1 = 0 := by have := hmul 1 1; rw [one_mul] at this; exact left_eq_add.1 this
  have hpow (x : G) (k : ℕ) : h (x ^ k) = k • h x := by
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ, hmul, ih, succ_nsmul]
  have hinv (x : G) : h x⁻¹ = - h x := by
    have := hmul x x⁻¹; rw [mul_inv_cancel, h1] at this; exact (neg_eq_of_add_eq_zero_right this.symm).symm
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  obtain ⟨s, hs⟩ := inK g
  set k : ℕ := (PadicInt.toZMod (-s)).val with hk0
  have hk : (p : ℤ_[p]) ∣ s + (k : ℤ_[p]) := by
    have e0 : PadicInt.toZMod (s + (k : ℤ_[p])) = 0 := by
      rw [map_add, map_natCast, hk0, ZMod.natCast_zmod_val, map_neg, add_neg_cancel]
    have m : s + (k : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := PadicInt.ker_toZMod (p := p) ▸ RingHom.mem_ker.2 e0
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at m
  set g1 := g * σ ^ k with hg1
  have e1 : (e g1 : ℤ_[p]) = (1 + (p : ℤ_[p]) ^ (b + 1) * s) * (1 + (p : ℤ_[p]) ^ (b + 1)) ^ k := by
    rw [hg1, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, hσ, ← hs]; ring
  have d1 : (p : ℤ_[p]) ^ (b + 1 + 1) ∣ (e g1 : ℤ_[p]) - 1 := by
    obtain ⟨r, hr⟩ := one_add_pow_sub ((p : ℤ_[p]) ^ (b + 1)) k
    obtain ⟨q, hq⟩ := hk
    refine ⟨q + (p : ℤ_[p]) ^ b * (s * k + r + (p : ℤ_[p]) ^ (b + 1) * s * r), ?_⟩
    rw [e1]
    linear_combination (1 + (p : ℤ_[p]) ^ (b + 1) * s) * hr + (p : ℤ_[p]) ^ (b + 1) * hq
  obtain ⟨w, hw1, hwp⟩ := exists_pRoot hp2 (by omega) d1
  have wu : IsUnit w := (isUnit_pow_iff hp.out.ne_zero).1 (hwp ▸ (e g1).isUnit)
  obtain ⟨z, hz⟩ := surj wu.unit (by simpa using hw1)
  have hu : wu.unit ^ p = e g1 := Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hwp])
  have en : e ((z ^ p)⁻¹ * g1) = 1 := by rw [map_mul, map_inv, map_pow, hz, hu, inv_mul_cancel]
  have := hN _ en
  rw [hmul, hinv, hpow, hV, neg_zero, zero_add, hg1, hmul, hpow, h0, smul_zero, add_zero] at this
  exact this

end ArtinAllFieldsProofs.LiftingAtP
