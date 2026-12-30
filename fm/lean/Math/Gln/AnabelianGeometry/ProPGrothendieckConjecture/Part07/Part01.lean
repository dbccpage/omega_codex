import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields

theorem ab_tors {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) {w : ℤ_[p]} (hw : (p : ℤ_[p]) ∣ w - 1) (h1 : w ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    w ^ n ≠ 1 := by
  intro e
  have hx : ¬ (p : ℤ_[p]) ∣ w := fun h => PadicInt.prime_p.not_dvd_one (by simpa using dvd_sub h hw)
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  have a1 := emultiplicity_pow_prime_pow_sub_pow_prime_pow PadicInt.prime_p (hp.out.odd_of_ne_two h2) hw hx k
  have a2 := emultiplicity_pow_sub_pow_of_prime PadicInt.prime_p (x := w ^ p ^ k) (y := 1 ^ p ^ k)
    (hw.trans (sub_dvd_pow_sub_pow _ _ _)) (fun h => hx (PadicInt.prime_p.dvd_of_dvd_pow h)) (n := m) (fun h => hm (by
      have := (PadicInt.norm_lt_one_iff_dvd _).2 h
      exact PadicInt.norm_natCast_lt_one_iff.1 this))
  rw [a1, ← pow_mul, e, (FiniteMultiplicity.of_prime_left PadicInt.prime_p (sub_ne_zero.2 h1)).emultiplicity_eq_multiplicity,
    one_pow, one_pow, sub_self, emultiplicity_zero, ← Nat.cast_add] at a2
  exact ENat.top_ne_coe _ a2

theorem ab_lc (p : ℕ) [Fact p.Prime] (k : ℕ) : IsLocallyConstant (PadicInt.toZModPow k : ℤ_[p] → ZMod (p ^ k)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have hp : (0 : ℝ) < (p : ℝ) ^ (-k : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.closedBall_mem_nhds x hp] with y hy
  rwa [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero] at hy

def AB' : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (u : ℤ_[p]ˣ), u ^ (p - 1) ≠ 1 →
  ¬ IsOfFinOrder u ∧ ∃ κ : ℤ_[p]ˣ →* Ωˣ, IsLocallyConstant κ ∧ (∃ m : ℕ, ∀ v, κ v ^ p ^ m = 1) ∧ κ u ≠ 1

example : AB' ↔ FiniteCharactersSeePrincipalUnits := by
  constructor
  · intro h p _ Ω _ _ _ u h2 hu
    obtain ⟨a, κ, b, ⟨m, c⟩, d⟩ := h p h2 Ω u hu
    exact ⟨fun n hn e => a (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, e⟩), m, κ, b, MonoidHom.ext c, d⟩
  · intro h p _ h2 Ω _ _ _ u hu
    obtain ⟨a, m, κ, b, c, d⟩ := h p Ω u h2 hu
    refine ⟨fun f => ?_, κ, b, ⟨m, fun v => DFunLike.congr_fun c v⟩, d⟩
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 f
    exact a n hn.ne' e

theorem ab : FiniteCharactersSeePrincipalUnits := by
  intro p hp Ω _ _ _ u h2 hu
  have hw : ((u ^ (p - 1) : ℤ_[p]ˣ) : ℤ_[p]) ≠ 1 := fun e => hu (Units.val_eq_one.1 e)
  constructor
  · intro n hn e
    refine ab_tors h2 ?_ hw hn (by rw [← Units.val_pow_eq_pow_val, pow_right_comm, e, one_pow, Units.val_one])
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one,
      Units.val_pow_eq_pow_val, map_pow, ZMod.pow_card_sub_one_eq_one (u.isUnit.map _).ne_zero, sub_self]
  · obtain ⟨k, hk⟩ := not_forall.1 (mt PadicInt.ext_of_toZModPow.1 hw)
    obtain _ | m := k
    · exact absurd (by
        have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        exact Subsingleton.elim _ _) hk
    let ρ : ℤ_[p]ˣ →* (ZMod (p ^ (m + 1)))ˣ := Units.map (PadicInt.toZModPow (m + 1) : ℤ_[p] →+* _).toMonoidHom
    have : NeZero (Monoid.exponent (ZMod (p ^ (m + 1)))ˣ : Ω) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ Ω (a := ρ (u ^ (p - 1)))
      (fun e => hk (by simpa [ρ] using congrArg Units.val e))
    refine ⟨m, (χ.comp ρ) ^ (p - 1), ?_, MonoidHom.ext fun v => ?_, by simpa using hχ⟩
    · have : IsLocallyConstant ρ := IsLocallyConstant.desc ρ Units.val
        ((ab_lc p (m + 1)).comp_continuous Units.continuous_val) Units.val_injective
      exact this.comp fun x => χ x ^ (p - 1)
    · change (χ (ρ v) ^ (p - 1)) ^ p ^ m = 1
      rw [← pow_mul, mul_comm, ← Nat.totient_prime_pow_succ hp.out, ← map_pow, ZMod.pow_totient, map_one]

end FinitelyGeneratedFields
end ProPGrothendieck
