import Mathlib
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.RationalGaloisHomLine

theorem tendsto_units {l : ℕ} [Fact l.Prime] (w : ℕ → (ℤ_[l])ˣ) (e : ℕ → ℕ) (he : Tendsto e atTop atTop)
    (hw : ∀ n, PadicInt.toZModPow (e n) (w n : ℤ_[l]) = 1) : Tendsto w atTop (𝓝 1) := by
  rw [Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff, Units.val_one, tendsto_iff_norm_sub_tendsto_zero]
  have l1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have t : Tendsto (fun n => ((l : ℝ)⁻¹) ^ (e n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ l1)).comp he
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) t
  have hm : (w n : ℤ_[l]) - 1 ∈ Ideal.span {(l : ℤ_[l]) ^ (e n)} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hw, map_one, sub_self]
  have := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 hm
  simpa [Function.comp, zpow_neg, zpow_natCast, inv_pow] using this

theorem const_zero {p : ℕ} [Fact p.Prime] {a : ℝ} (h : Tendsto (fun _ : ℕ => a) atTop (𝓝 0)) : a = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h

theorem zero_of_tendsto {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime]
    (f : G →* Multiplicative ℚ_[p]) (hf : Continuous f) (w : ℕ → G) (tw : Tendsto w atTop (𝓝 1)) (u : G)
    (c : ℕ → ℚ_[p]) (r : ℝ) (hr : r ≠ 0) (hc : ∀ n, ‖c n‖ = r) (e : ∀ n, (f (w n)).toAdd = c n * (f u).toAdd) :
    f u = 1 := by
  have t := (hf.tendsto 1).comp tw
  rw [map_one] at t
  have t2 : Tendsto (fun n => ‖(f (w n)).toAdd‖) atTop (𝓝 0) := by
    have := (continuous_norm.tendsto (0 : ℚ_[p])).comp ((continuous_toAdd.tendsto _).comp t)
    rwa [norm_zero] at this
  simp only [e, norm_mul, hc] at t2
  have z := const_zero (p := p) t2
  rcases mul_eq_zero.1 z with h | h
  · exact absurd h hr
  · exact toAdd_eq_zero.1 (norm_eq_zero.1 h)

theorem units_trivial {l p : ℕ} [Fact l.Prime] [Fact p.Prime] (hlp : l ≠ p)
    (f : (ℤ_[l])ˣ →* Multiplicative ℚ_[p]) (hf : Continuous f) (u : (ℤ_[l])ˣ) : f u = 1 := by
  have hl := (Fact.out : l.Prime)
  let c : ℕ → ℕ := fun n => Nat.card (ZMod (l ^ (n + 1)))ˣ
  have hc : ∀ n, c n = l ^ n * (l - 1) := fun n => by
    simp only [c, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hl (Nat.succ_pos n),
      Nat.succ_sub_one]
  let w : ℕ → (ℤ_[l])ˣ := fun n => u ^ c n
  have hw : ∀ n, PadicInt.toZModPow (n + 1) (w n : ℤ_[l]) = 1 := fun n => by
    show PadicInt.toZModPow (n + 1) ((u ^ c n : (ℤ_[l])ˣ) : ℤ_[l]) = 1
    rw [Units.val_pow_eq_pow_val, map_pow]
    have h := congrArg Units.val (pow_card_eq_one' (x := Units.map
      (PadicInt.toZModPow (n + 1) : ℤ_[l] →+* ZMod (l ^ (n + 1))).toMonoidHom u))
    rw [Units.val_pow_eq_pow_val, Units.coe_map, Units.val_one] at h
    exact h
  have nl : ‖(l : ℚ_[p])‖ = 1 := by
    have h1 : ¬ (p : ℤ) ∣ (l : ℤ) := fun h => hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).1
      (Int.natCast_dvd_natCast.1 h)).symm
    have := Padic.norm_int_le_one (p := p) (l : ℤ)
    have h2 := mt (Padic.norm_intCast_lt_one_iff (p := p) (k := (l : ℤ))).1 h1
    push_cast at this h2
    exact le_antisymm this (not_lt.1 h2)
  have l1 : ((l - 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by have := hl.two_le; omega)
  refine zero_of_tendsto f hf w (tendsto_units w (fun n => n + 1) (tendsto_add_atTop_nat 1) hw) u
    (fun n => (l : ℚ_[p]) ^ n * ((l - 1 : ℕ) : ℚ_[p])) _ (norm_ne_zero_iff.2 l1) (fun n => ?_) (fun n => ?_)
  · rw [norm_mul, norm_pow, nl, one_pow, one_mul]
  · simp only [w, map_pow, toAdd_pow, nsmul_eq_mul, hc, Nat.cast_mul, Nat.cast_pow]

theorem units_line {p : ℕ} [Fact p.Prime] : ∃ u0 : (ℤ_[p])ˣ, ∀ f : (ℤ_[p])ˣ →* Multiplicative ℚ_[p],
    Continuous f → f u0 = 1 → ∀ u, f u = 1 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j + 1 + 2 ≤ p * (j + 1) := by
    by_cases h2 : p = 2
    · subst h2; exact ⟨1, le_refl _⟩
    · refine ⟨0, ?_⟩
      have := hp.two_le
      simp only [zero_add, mul_one]; omega
  set m := j + 1 with hm
  have pm : ‖(p : ℤ_[p]) ^ m‖ < 1 := by
    rw [norm_pow, PadicInt.norm_p]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (by omega)
  have hU : IsUnit ((1 : ℤ_[p]) + (p : ℤ_[p]) ^ m) := by
    by_contra h
    have h1 := PadicInt.mem_nonunits.1 h
    have h3 := PadicInt.nonarchimedean (1 + (p : ℤ_[p]) ^ m) (-((p : ℤ_[p]) ^ m))
    rw [add_neg_cancel_right, norm_neg, norm_one] at h3
    exact absurd h3 (not_le.2 (max_lt h1 pm))
  refine ⟨hU.unit, fun f hf h0 u => ?_⟩
  have h1 : ¬ (p : ℤ) ∣ 1 := fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  have key : ∀ n : ℕ, ∃ k : ℤ, (Units.map (PadicInt.toZModPow (n + m) : ℤ_[p] →+* ZMod (p ^ (n + m))).toMonoidHom hU.unit) ^ k =
      (Units.map (PadicInt.toZModPow (n + m) : ℤ_[p] →+* ZMod (p ^ (n + m))).toMonoidHom u) ^ (p ^ j * (p - 1)) := fun n => by
    set φ := (PadicInt.toZModPow (n + m) : ℤ_[p] →+* ZMod (p ^ (n + m))).toMonoidHom
    have e1 := Subgroup.index_mul_card (Subgroup.zpowers (Units.map φ hU.unit))
    have o := ZMod.orderOf_one_add_mul_prime_pow hp m (by omega) hj 1 h1 n
    simp only [Int.cast_one, mul_one] at o
    have o2 : orderOf (Units.map φ hU.unit) = p ^ n := by
      rw [← orderOf_units, Units.coe_map, IsUnit.unit_spec]
      simpa [φ] using o
    rw [Nat.card_zpowers, o2, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by omega)] at e1
    have e2 : (Subgroup.zpowers (Units.map φ hU.unit)).index = p ^ j * (p - 1) := by
      refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos n) (e1.trans ?_)
      rw [show n + m - 1 = j + n by omega, pow_add]; ring
    have := Subgroup.pow_index_mem (Subgroup.zpowers (Units.map φ hU.unit)) (Units.map φ u)
    rw [e2] at this
    exact Subgroup.mem_zpowers_iff.1 this
  choose k hk using key
  let w : ℕ → (ℤ_[p])ˣ := fun n => u ^ (p ^ j * (p - 1)) * (hU.unit ^ k n)⁻¹
  have hw : ∀ n, PadicInt.toZModPow (n + m) (w n : ℤ_[p]) = 1 := fun n => by
    have h : Units.map (PadicInt.toZModPow (n + m) : ℤ_[p] →+* ZMod (p ^ (n + m))).toMonoidHom (w n) = 1 := by
      simp only [w, map_mul, map_inv, map_pow, map_zpow, hk n, mul_inv_cancel]
    have h2 := congrArg Units.val h
    rw [Units.coe_map, Units.val_one] at h2
    exact h2
  have l1 : (((p ^ j * (p - 1) : ℕ)) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by have := hp.two_le; omega))
  refine zero_of_tendsto f hf w (tendsto_units w (fun n => n + m) (tendsto_add_atTop_nat m) hw) u
    (fun _ => ((p ^ j * (p - 1) : ℕ) : ℚ_[p])) _ (norm_ne_zero_iff.2 l1) (fun n => rfl) (fun n => ?_)
  simp only [w, map_mul, map_inv, map_zpow, h0, one_zpow, inv_one, mul_one, map_pow, toAdd_pow, nsmul_eq_mul]

end ArtinGaloisProofs.RationalGaloisHomLine
