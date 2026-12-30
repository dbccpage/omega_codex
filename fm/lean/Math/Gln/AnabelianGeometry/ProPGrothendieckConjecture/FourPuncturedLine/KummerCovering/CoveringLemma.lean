import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CoveringStatements

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.K
open ProPGrothendieck.MeasureValuedCocycles
theorem dvd_sq_sub_one_iff {p : ℕ} [hp : Fact p.Prime] (h : p ≠ 2) (u c : ℤ_[p]) : c ∣ u ^ 2 - 1 ↔ c ∣ u - 1 ∨ c ∣ u + 1 := by
  have t : IsUnit ((1 - u) + (u + 1)) := by
    rw [show (1 - u) + (u + 1) = ((2 : ℕ) : ℤ_[p]) by push_cast; ring, PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes hp.out Nat.prime_two).2 h
  rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring]
  refine ⟨fun d => ?_, fun d => d.elim (·.mul_right _) (·.mul_left _)⟩
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add t with a | a
  · exact .inr ((IsUnit.dvd_mul_left (by simpa using a.neg)).1 d)
  · exact .inl (a.dvd_mul_right.1 d)
theorem kummerCoveringGroupStatement_holds : ProPGrothendieck.FourPuncturedLine.K.KummerCoveringGroupStatement := by
  intro p hp K _ _ _ g m h
  have : NeZero (p : K) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  have : NeZero ((p ^ m : ℕ) : K) := ⟨by exact_mod_cast pow_ne_zero m hp.out.ne_zero⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  obtain ⟨n, s, e⟩ : ∃ n : ℕ, (∀ z, z ^ p ^ m = 1 → g z = z ^ n) ∧ PadicInt.toZModPow m (cy p ℚ K g : ℤ_[p]) = n :=
    ⟨_, fun z o => cyclotomicCharacter.spec p g.toRingEquiv z o, (ZMod.natCast_zmod_val _).symm⟩
  have d : ∀ c : ℤ, (p : ℤ_[p]) ^ m ∣ cy p ℚ K g + c ↔ ((p ^ m : ℕ) : ℤ) ∣ n + c := fun c => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_add, e, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  have d1 := d (-1)
  have d2 := d 1
  rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at d1
  rw [Int.cast_one] at d2
  have k : ∀ z : K, z ^ p ^ m = 1 → (g (z + z⁻¹) = z + z⁻¹ ↔ z ^ ((n : ℤ) + -1) = 1 ∨ z ^ ((n : ℤ) + 1) = 1) := fun z o => by
    have z0 : z ≠ 0 := ne_zero_pow (NeZero.ne _) (o ▸ one_ne_zero)
    have w0 := pow_ne_zero n z0
    rw [map_add, map_inv₀, s z o, zpow_add₀ z0, zpow_add₀ z0, zpow_natCast, zpow_neg, zpow_one, ← sub_eq_zero, ← sub_eq_zero (b := (1 : K)), ← sub_eq_zero (a := z ^ n * z), ← mul_eq_zero,
      ← mul_eq_zero_iff_left w0]
    exact iff_of_eq (congrArg (· = 0) (by field))
  rw [dvd_sq_sub_one_iff h, d1, d2]
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (p ^ m)
  refine ⟨fun a z o => (k z o).2 (a.imp ?_ ?_), fun a => ((k ζ hζ.pow_eq_one).1 (a ζ hζ.pow_eq_one)).imp (hζ.zpow_eq_one_iff_dvd _).1 (hζ.zpow_eq_one_iff_dvd _).1⟩ <;>
  · rintro ⟨c, r⟩
    rw [r, zpow_mul, zpow_natCast, o, one_zpow]
end ProPGrothendieck.FourPuncturedLine.K
