import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.PlacesAndInertia

open Polynomial
open scoped NumberField

namespace MumfordTateTateForms

theorem padicAlgCl_norm_intCast_le_one₂ {p : ℕ} [Fact p.Prime] (c : ℤ) : ‖(c : PadicAlgCl p)‖ ≤ 1 := by
  have h : (c : PadicAlgCl p) = ((c : ℚ_[p]) : PadicAlgCl p) := by
    exact (map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)) c).symm
  rw [h, PadicAlgCl.norm_extends]
  exact Padic.norm_int_le_one c

theorem padicAlgCl_norm_natCast_le_one {p : ℕ} [Fact p.Prime] (c : ℕ) : ‖(c : PadicAlgCl p)‖ ≤ 1 := by
  have := padicAlgCl_norm_intCast_le_one₂ (p := p) (c : ℤ)
  simpa using this

theorem padicAlgCl_norm_natCast_eq_one_of_coprime {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : p.Coprime c) :
    ‖(c : PadicAlgCl p)‖ = 1 := by
  have h : (c : PadicAlgCl p) = ((c : ℚ_[p]) : PadicAlgCl p) := by
    exact (map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) _).symm
  rw [h, PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.mpr hc

theorem padicAlgCl_norm_p_lt_one₂ {p : ℕ} [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by
    exact (map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) _).symm
  rw [h, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem padicAlgCl_norm_natCast_le_norm_p_of_dvd {p : ℕ} [Fact p.Prime] {c : ℕ} (hc : p ∣ c) :
    ‖(c : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p)‖ := by
  obtain ⟨t, rfl⟩ := hc
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (padicAlgCl_norm_natCast_le_one t)

theorem padicAlgCl_norm_eq_one_of_pow_eq_one {p : ℕ} [Fact p.Prime] {N : ℕ} (hN : N ≠ 0) {a : PadicAlgCl p}
    (ha : a ^ N = 1) : ‖a‖ = 1 := by
  have h : ‖a‖ ^ N = 1 := by rw [← norm_pow, ha, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg a) hN).mp h

theorem padicAlgCl_norm_geom_sum_le_one {p : ℕ} [Fact p.Prime] {u : PadicAlgCl p} (hu : ‖u‖ ≤ 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, u ^ i‖ ≤ 1 := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg u) hu

theorem one_le_norm_sub_of_rootsOfUnity_coprime {q : ℕ} [Fact q.Prime] {N : ℕ} (hN : q.Coprime N)
    {a b : PadicAlgCl q} (ha : a ^ N = 1) (hb : b ^ N = 1) (hab : a ≠ b) : 1 ≤ ‖b - a‖ := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact (Fact.out : q.Prime).one_lt.ne' (Nat.coprime_zero_right q |>.mp hN)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0] at ha
    exact zero_ne_one ha
  set u := b / a with hu
  have huN : u ^ N = 1 := by rw [hu, div_pow, ha, hb, div_one]
  have hu1 : u ≠ 1 := by
    intro h
    apply hab
    rw [hu, div_eq_one_iff_eq ha0] at h
    exact h.symm
  have hnu : ‖u‖ = 1 := padicAlgCl_norm_eq_one_of_pow_eq_one hN0 huN
  have hna : ‖a‖ = 1 := padicAlgCl_norm_eq_one_of_pow_eq_one hN0 ha
  have hsum : ∑ i ∈ Finset.range N, u ^ i = 0 := by
    have h := geom_sum_mul u N
    rw [huN, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hu1)
  have hNeq : (N : PadicAlgCl q) = ∑ i ∈ Finset.range N, (1 - u ^ i) := by
    rw [Finset.sum_sub_distrib, hsum, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hle : ‖(N : PadicAlgCl q)‖ ≤ ‖u - 1‖ := by
    rw [hNeq]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro i _
    have h := geom_sum_mul u i
    rw [← neg_sub, ← h, norm_neg, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (padicAlgCl_norm_geom_sum_le_one hnu.le i)
  have hba : b - a = a * (u - 1) := by
    rw [hu, mul_sub, mul_div_cancel₀ _ ha0, mul_one]
  rw [hba, norm_mul, hna, one_mul]
  rw [padicAlgCl_norm_natCast_eq_one_of_coprime hN] at hle
  exact hle

theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one₈ {p : ℕ} [Fact p.Prime] {u : PadicAlgCl p} {m : ℕ}
    (hu : u ^ (p ^ m) = 1) : ‖u - 1‖ < 1 := by
  have hp : p.Prime := Fact.out
  have hN0 : p ^ m ≠ 0 := pow_ne_zero _ hp.ne_zero
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, pow_one] at hu
    rw [hu, sub_self, norm_zero]
    exact zero_lt_one
  set w := u - 1 with hw
  have hnu : ‖u‖ = 1 := padicAlgCl_norm_eq_one_of_pow_eq_one hN0 hu
  have hwle : ‖w‖ ≤ 1 := by
    calc ‖w‖ = ‖u + (-1)‖ := by rw [hw, sub_eq_add_neg]
      _ ≤ max ‖u‖ ‖(-1 : PadicAlgCl p)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [hnu, norm_neg, norm_one, max_self]
  obtain ⟨n, hn⟩ : ∃ n, p ^ m = n + 1 := ⟨p ^ m - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hN0)).symm⟩
  have h1 := add_pow w 1 (p ^ m)
  have hw1 : w + 1 = u := by rw [hw, sub_add_cancel]
  rw [hw1, hu] at h1
  rw [hn, Finset.sum_range_succ, Finset.sum_range_succ'] at h1
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_self,
    Nat.sub_self] at h1
  clear_value w
  have hwN : w ^ (n + 1) = -∑ k ∈ Finset.range n, w ^ (k + 1) * ((n + 1).choose (k + 1) : PadicAlgCl p) := by
    linear_combination -h1
  have hlt : ‖w ^ (n + 1)‖ < 1 := by
    rw [hwN, norm_neg]
    refine lt_of_le_of_lt ?_ (padicAlgCl_norm_p_lt_one₂ (p := p))
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
    intro k hk
    rw [norm_mul]
    have hk' : k < n := Finset.mem_range.mp hk
    have hdvd : p ∣ (p ^ m).choose (k + 1) :=
      Nat.Prime.dvd_choose_pow hp (Nat.succ_ne_zero k) (by omega)
    rw [hn] at hdvd
    calc ‖w ^ (k + 1)‖ * ‖((n + 1).choose (k + 1) : PadicAlgCl p)‖
        ≤ 1 * ‖(p : PadicAlgCl p)‖ := by
          apply mul_le_mul _ (padicAlgCl_norm_natCast_le_norm_p_of_dvd hdvd) (norm_nonneg _) zero_le_one
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hwle
      _ = ‖(p : PadicAlgCl p)‖ := one_mul _
  rw [norm_pow] at hlt
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg w) (Nat.succ_ne_zero n)).mp hlt

theorem toZModPow_cyclotomicCharacter_eq_one_of_fix {p : ℕ} [Fact p.Prime] (σ : ℂ ≃+* ℂ) (n : ℕ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (p ^ n)) (h : σ ζ = ζ) :
    PadicInt.toZModPow n (cyclotomicCharacter ℂ p σ : ℤ_[p]) = 1 := by
  have hp : p.Prime := Fact.out
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hs := cyclotomicCharacter.spec p (n := n) σ ζ hζ.pow_eq_one
  set c := PadicInt.toZModPow n (cyclotomicCharacter ℂ p σ : ℤ_[p]) with hc
  rw [h] at hs
  have hmod : c.val ≡ 1 [MOD p ^ n] := by
    have h2 : ζ ^ c.val = ζ ^ 1 := by rw [pow_one]; exact hs.symm
    have h3 := (IsOfFinOrder.pow_eq_pow_iff_modEq (hζ.isOfFinOrder (pow_ne_zero _ hp.ne_zero))).mp h2
    rwa [← hζ.eq_orderOf] at h3
  rw [← ZMod.natCast_zmod_val c, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact hmod

theorem exists_finite_field_cyclotomicCharacter_trivial_mod (p : ℕ) [Fact p.Prime] (ν : ℕ) : ∃ F' : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ F' ∧ ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ F', σ z = z) →
      PadicInt.toZModPow ν (cyclotomicCharacter ℂ p σ : ℤ_[p]) = 1 := by
  have hp : p.Prime := Fact.out
  have hN : p ^ ν ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hζ := Complex.isPrimitiveRoot_exp (p ^ ν) hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (p ^ ν : ℕ))
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral (Nat.pos_of_ne_zero hN)).tower_top
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hint, ?_⟩
  intro σ hσ
  exact toZModPow_cyclotomicCharacter_eq_one_of_fix σ ν hζ (hσ ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ))

theorem cyclotomicCharacter_eq_one_of_inert_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : q ≠ p)
    {ι : Qb →+* PadicAlgCl q} {σ : ℂ ≃+* ℂ} (hσ : Inert ι σ) : cyclotomicCharacter ℂ p σ = 1 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  apply Units.ext
  rw [Units.val_one]
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_one]
  have hN : p ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hζ := Complex.isPrimitiveRoot_exp (p ^ n) hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (p ^ n : ℕ))
  apply toZModPow_cyclotomicCharacter_eq_one_of_fix σ n hζ
  have hs := cyclotomicCharacter.spec p (n := n) σ ζ hζ.pow_eq_one
  set c := (PadicInt.toZModPow n (cyclotomicCharacter ℂ p σ : ℤ_[p])).val with hc
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral (Nat.pos_of_ne_zero hN)).tower_top
  let x : Qb := ⟨ζ, hint⟩
  have hxN : x ^ (p ^ n) = 1 := by
    apply Subtype.ext
    simp only [IntermediateField.coe_pow, IntermediateField.coe_one, x]
    exact hζ.pow_eq_one
  have hιx : (ι x) ^ (p ^ n) = 1 := by rw [← map_pow, hxN, map_one]
  have hιy : (ι (x ^ c)) ^ (p ^ n) = 1 := by
    rw [map_pow, ← pow_mul, mul_comm, pow_mul, hιx, one_pow]
  have hcop : q.Coprime (p ^ n) := ((Nat.coprime_primes hq hp).mpr h).pow_right n
  have hy : ((x ^ c : Qb) : ℂ) = σ ((x : Qb) : ℂ) := by
    simp only [IntermediateField.coe_pow, x]
    exact hs.symm
  have hlt := hσ x (x ^ c) hy (le_of_eq (padicAlgCl_norm_eq_one_of_pow_eq_one hN hιx))
  have heq : ι x = ι (x ^ c) := by
    by_contra hne
    exact absurd hlt (not_lt.mpr (one_le_norm_sub_of_rootsOfUnity_coprime hcop hιx hιy hne))
  have hxy : x = x ^ c := ι.injective heq
  have := congrArg (fun t : Qb => (t : ℂ)) hxy
  simp only [IntermediateField.coe_pow, x] at this
  rw [hs]
  exact this.symm

end MumfordTateTateForms
