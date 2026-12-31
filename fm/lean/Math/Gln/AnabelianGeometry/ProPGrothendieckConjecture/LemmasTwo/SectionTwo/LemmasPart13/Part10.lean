import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
variable {p : ℕ} [Fact p.Prime] {k : ℤ_[p] → ℤ_[p]} (H : isAdditiveSmallNearOne k)
theorem padicInt_isUnit_add_pow_mul {u : ℤ_[p]} (hu : IsUnit u) {i : ℕ} (hi : 1 ≤ i) (x : ℤ_[p]) : IsUnit (u + (p : ℤ_[p]) ^ i * x) :=
  padicInt_isUnit_iff_not_dvd.2 fun o => padicInt_isUnit_iff_not_dvd.1 hu ((dvd_add_left ((dvd_pow_self _ (by omega)).mul_right x)).1 o)
theorem padicInt_dvd_intCast_iff (x : ℤ) : (p : ℤ_[p]) ∣ (x : ℤ_[p]) ↔ (p : ℤ) ∣ x := by rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]
include H
theorem eq_of_weighted_character_sum_eq {α β A0 B0 m1 : ℤ_[p]} {v w c' : ℕ} (uB : IsUnit B0) (um : IsUnit m1) (e : A0 + B0 = (p : ℤ_[p]) ^ v * m1)
    (ns : ¬ (p : ℤ_[p]) ^ w ∣ k B0 - k (A0 + B0) + β) (hc : 2 * v + 2 + w ≤ c') (a' s s' : ℤ_[p])
    (E : knF k α β (A0 + (p : ℤ_[p]) ^ c' * a') (B0 + (p : ℤ_[p]) ^ c' * s) = knF k α β (A0 + (p : ℤ_[p]) ^ c' * a') (B0 + (p : ℤ_[p]) ^ c' * s')) : s = s' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  by_contra ne
  have p0 : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  have e' : (A0 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * a') + (B0 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * s) = (p : ℤ_[p]) ^ v * (m1 + (p : ℤ_[p]) ^ (v + 2 + w + d) * (a' + s)) := by linear_combination e
  have E' : knF k α β (A0 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * a') (B0 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * s + (p : ℤ_[p]) ^ (v + 1) * ((p : ℤ_[p]) ^ (v + 1 + w + d) * (s' - s))) =
      knF k α β (A0 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * a') (B0 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * s) := by
    rw [E]
    congr 1
    ring
  obtain ⟨r, hr⟩ := exists_character_difference_relation H (padicInt_isUnit_add_pow_mul uB (by omega) s) (padicInt_isUnit_add_pow_mul um (by omega) (a' + s)) e' E'
  have hr2 := (mul_eq_zero.1 hr).resolve_left (mul_ne_zero (pow_ne_zero _ p0) (mul_ne_zero (pow_ne_zero _ p0) (sub_ne_zero.2 (Ne.symm ne))))
  have sg : (p : ℤ_[p]) ^ w ∣ k (B0 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * s) - k ((A0 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * a') + (B0 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * s)) + β := by
    refine ⟨-((p : ℤ_[p]) ^ d * (s' - s) * r), mul_left_cancel₀ (pow_ne_zero (2 * v + 2) p0) ?_⟩
    linear_combination hr2
  obtain ⟨b, rfl⟩ := uB
  obtain ⟨μ, rfl⟩ := um
  have d1 : (p : ℤ_[p]) ^ (w + 2) ∣ (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * s * (b⁻¹ : ℤ_[p]ˣ) := Dvd.intro ((p : ℤ_[p]) ^ (2 * v + d) * s * (b⁻¹ : ℤ_[p]ˣ)) (by ring)
  have d2 : (p : ℤ_[p]) ^ (w + 2) ∣ (p : ℤ_[p]) ^ (v + 2 + w + d) * (a' + s) * (μ⁻¹ : ℤ_[p]ˣ) := Dvd.intro ((p : ℤ_[p]) ^ (v + d) * (a' + s) * (μ⁻¹ : ℤ_[p]ˣ)) (by ring)
  have pw : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (w + 2) := dvd_pow_self _ (by omega)
  have n0 : A0 + (b : ℤ_[p]) ≠ 0 := e ▸ mul_ne_zero (pow_ne_zero _ p0) μ.ne_zero
  have k1 : k (b + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * s) = k b + k (1 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * s * (b⁻¹ : ℤ_[p]ˣ)) := by
    rw [← H.1 _ b.ne_zero _ (isUnit_one_add_of_dvd (pw.trans d1)).ne_zero]
    exact congrArg k (by linear_combination (-((p : ℤ_[p]) ^ (2 * v + 2 + w + d) * s)) * b.mul_inv)
  have k2 : k ((A0 + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * a') + (b + (p : ℤ_[p]) ^ (2 * v + 2 + w + d) * s)) = k (A0 + b) + k (1 + (p : ℤ_[p]) ^ (v + 2 + w + d) * (a' + s) * (μ⁻¹ : ℤ_[p]ˣ)) := by
    rw [← H.1 _ n0 _ (isUnit_one_add_of_dvd (pw.trans d2)).ne_zero]
    exact congrArg k (by linear_combination e' - (1 + (p : ℤ_[p]) ^ (v + 2 + w + d) * (a' + s) * (μ⁻¹ : ℤ_[p]ˣ)) * e - ((p : ℤ_[p]) ^ v * ((p : ℤ_[p]) ^ (v + 2 + w + d) * (a' + s))) * μ.mul_inv)
  rw [k1, k2] at sg
  have fin := dvd_add (dvd_sub sg (lipschitz_pow_dvd_character_one_add_of_pow_add_two_dvd H w _ d1)) (lipschitz_pow_dvd_character_one_add_of_pow_add_two_dvd H w _ d2)
  exact ns (fin.trans (dvd_of_eq (by ring)))
theorem apply_unit_eq_zero_of_zero_near_one (Z : ∀ x, (p : ℤ_[p]) ∣ x → k (1 + x) = 0) {u : ℤ_[p]} (hu : IsUnit u) : k u = 0 := by
  have d : (p : ℤ_[p]) ∣ u ^ (p - 1) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, map_one,
      ZMod.pow_card_sub_one_eq_one (hu.map (PadicInt.toZMod (p := p))).ne_zero, sub_self]
  have e := Z _ d
  rw [add_sub_cancel, additive_character_map_pow H hu.ne_zero] at e
  exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (by have := (Fact.out : p.Prime).two_le; omega))
theorem apply_pow_mul_unit_eq_mul (Z : ∀ x, (p : ℤ_[p]) ∣ x → k (1 + x) = 0) {u : ℤ_[p]} (hu : IsUnit u) (v : ℕ) : k ((p : ℤ_[p]) ^ v * u) = v * k p := by
  rw [H.1 _ (pow_ne_zero _ PadicInt.prime_p.ne_zero) _ hu.ne_zero, apply_unit_eq_zero_of_zero_near_one H Z hu, add_zero, additive_character_map_pow H PadicInt.prime_p.ne_zero]
theorem int_eq_of_character_eq_of_principal_unit (J : ∀ x, (p : ℤ_[p]) ^ 2 ∣ x → k (1 + x) = 0 → x = 0) (p2 : p ≠ 2) {N1 N2 : ℤ} {ξ : ℤ_[p]} (n2 : N2 ≠ 0) (pξ : (p : ℤ_[p]) ∣ ξ) (e : (N1 : ℤ_[p]) = N2 * (1 + ξ))
    (q : k N1 = k N2) : N1 = N2 := by
  rw [e, H.1 _ (Int.cast_ne_zero.2 n2) _ (isUnit_one_add_of_dvd pξ).ne_zero] at q
  have z : k (1 + ξ) = 0 := left_eq_add.1 q.symm
  have d := dvd_sub_pow_of_dvd_sub (R := ℤ_[p]) (p := p) (a := 1 + ξ) (b := 1) (by simpa using pξ) 1
  rw [one_pow, pow_one] at d
  have o := J _ d (by rw [add_sub_cancel, additive_character_map_pow H (isUnit_one_add_of_dvd pξ).ne_zero, z, mul_zero])
  have f : ((N1 ^ p : ℤ) : ℤ_[p]) = ((N2 ^ p : ℤ) : ℤ_[p]) := by
    push_cast
    rw [e, mul_pow, sub_eq_zero.1 o, mul_one]
  exact ((Fact.out : p.Prime).odd_of_ne_two p2).strictMono_pow.injective (Int.cast_injective f)
end ProPGrothendieck.MotivicMarkedExtensions.G
