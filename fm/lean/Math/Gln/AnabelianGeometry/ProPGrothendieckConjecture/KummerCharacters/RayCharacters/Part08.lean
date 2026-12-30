import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
theorem zmod_eq_natCast_of_primitiveRoot_pow_eq {Ω : Type} [Field Ω] {N : ℕ} [NeZero N] {ζ : Ω} (h : IsPrimitiveRoot ζ N) {a : ZMod N} {n : ℕ} (e : ζ ^ a.val = ζ ^ n) : a = n := by
  rw [← Nat.mod_add_div n N, pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one] at e
  rw [← ZMod.natCast_mod, ← h.pow_inj a.val_lt (Nat.mod_lt _ (NeZero.pos N)) e, ZMod.natCast_zmod_val]
theorem KY_holds : KummerCharacterProperties := by
  intro p _ Ω _ _ _ _ κ hκ
  have hp : p.Prime := Fact.out
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  choose ζ z1 z2 using hκ
  have nz : ∀ k, NeZero (p ^ k) := fun k => ⟨pow_ne_zero _ hp.ne_zero⟩
  have rt : ∀ k (x : Ω), x ≠ 0 → ∃ ρ, ρ ≠ 0 ∧ ρ ^ p ^ k = x := fun k x x0 =>
    (IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.pos k)).imp fun ρ e => ⟨fun r => x0 (by rw [← e, r, zero_pow (nz k).1]), e⟩
  have uq : ∀ k (ρ : Ω) g (n : ℕ), ρ ≠ 0 → cy p ℚ Ω g = 1 → g ρ = ζ k ^ n * ρ → PadicInt.toZModPow k (κ (ρ ^ p ^ k) g) = n := fun k ρ g n r c e =>
    zmod_eq_natCast_of_primitiveRoot_pow_eq (z1 k) (mul_right_cancel₀ r ((z2 k ρ g r c (by rw [map_pow, e, mul_pow, ← pow_mul, mul_comm n, pow_mul, (z1 k).pow_eq_one, one_pow, one_mul])).symm.trans e))
  have mul : ∀ g, cy p ℚ Ω g = 1 → ∀ x, x ≠ 0 → g x = x → ∀ y, y ≠ 0 → g y = y → κ (x * y) g = κ x g + κ y g := fun g c x x0 gx y y0 gy => PadicInt.ext_of_toZModPow.1 fun k => by
    obtain ⟨ρ, r, rfl⟩ := rt k x x0
    obtain ⟨σ, s, rfl⟩ := rt k y y0
    rw [← mul_pow, uq k _ g _ (mul_ne_zero r s) c (by rw [map_mul, z2 k ρ g r c gx, z2 k σ g s c gy, mul_mul_mul_comm, ← pow_add]), map_add]
    simp only [Nat.cast_add, ZMod.natCast_zmod_val]
  intro x x0
  refine ⟨continuousOn_iff_continuous_restrict.2 (continuous_of_isLocallyConstant_toZModPow₂ _ fun k => ?_), fun g c gx => ⟨fun h d hx => PadicInt.ext_of_toZModPow.1 fun k => ?_, mul g c x x0 gx, fun o => ?_,
    fun γ => PadicInt.ext_of_toZModPow.1 fun k => ?_, fun ε q e m n i => PadicInt.ext_of_toZModPow.1 fun k => ?_⟩⟩
  · obtain ⟨ρ, r, rfl⟩ := rt k x x0
    refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(fun h => g.1⁻¹ * h.1) ⁻¹' MulAction.stabilizer (Ω ≃ₐ[ℚ] Ω) ρ,
      (stabilizer_isOpen_of_isIntegral (K := ℚ) ρ).preimage (by fun_prop), by simp, fun h m => ?_⟩
    have : h.1 ρ = g.1 ρ := by simpa using congrArg g.1 (show (g.1⁻¹ * h.1) ρ = ρ from m)
    exact (uq k ρ h.1 _ r h.2.1 (this.trans (z2 k ρ g.1 r g.2.1 g.2.2))).trans (ZMod.natCast_zmod_val _)
  · obtain ⟨ρ, r, rfl⟩ := rt k x x0
    rw [uq k ρ _ _ r (by rw [map_mul, c, d, mul_one]) (by
      rw [AlgEquiv.mul_apply, z2 k ρ h r d hx, map_mul, map_pow, fixes_primitiveRoot_of_cyclotomicCharacter_eq_one p ℚ Ω g c k _ (z1 k), z2 k ρ g r c gx, ← mul_assoc, ← pow_add]), map_add, add_comm]
    simp only [Nat.cast_add, ZMod.natCast_zmod_val]
  · have : ∀ n : ℕ, κ (x ^ (n + 1)) g = (n + 1) * κ x g := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul g c _ (pow_ne_zero _ x0) (by rw [map_pow, gx]) x x0 gx, ih]; push_cast; ring
    obtain ⟨n, n0, e⟩ := o.exists_pow_eq_one
    have := this n
    rw [pow_succ, e, one_mul, add_mul, one_mul, right_eq_add, mul_eq_zero] at this
    exact this.resolve_left (Nat.cast_ne_zero.2 n0.ne')
  · obtain ⟨ρ, r, rfl⟩ := rt k x x0
    rw [map_pow, uq k _ _ _ ((map_ne_zero γ).2 r) (by simp [c]) (by
      rw [← AlgEquiv.mul_apply, inv_mul_cancel_right, AlgEquiv.mul_apply, z2 k ρ g r c gx, map_mul, map_pow, galois_rootOfUnity_eq_pow_cyclotomicChar p ℚ Ω γ k _ (z1 k).pow_eq_one, ← pow_mul]), map_mul]
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  · obtain ⟨ρ, r, rfl⟩ := rt k x x0
    have a := z2 k ρ g r c gx
    generalize PadicInt.toZModPow k (κ (ρ ^ p ^ k) g) = t at a ⊢
    let R : 𝓞 Ω := ⟨ρ, IsIntegral.of_pow (pow_pos hp.pos k) (e ▸ ε.1.2)⟩
    let Z : 𝓞 Ω := ⟨ζ k, (z1 k).isIntegral (pow_pos hp.pos k)⟩
    have b : (Z ^ t.val - 1) * R ∈ q := by
      have e2 : (Z ^ t.val - 1) * R = g • R - R := Subtype.ext (show (ζ k ^ t.val - 1) * ρ = g ρ - ρ by rw [a]; ring)
      rw [e2]; exact i R
    have u : R ∉ q := fun l => m.ne_top (q.eq_top_of_isUnit_mem (q.pow_mem_of_mem l _ (pow_pos hp.pos k)) ((show R ^ p ^ k = ε from Subtype.ext e.symm) ▸ ε.isUnit))
    have f := Ideal.Quotient.eq.2 ((m.isPrime.mem_or_mem b).resolve_right u)
    have s := geom_sum_mul (Z ^ t.val) (p ^ k)
    rw [← pow_mul, mul_comm t.val, pow_mul, show Z ^ p ^ k = 1 from Subtype.ext (z1 k).pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at s
    rcases s with s | s
    · have := congrArg (Ideal.Quotient.mk q) s
      rw [map_sum, Finset.sum_congr rfl fun j _ => by rw [map_pow, f, map_one, one_pow], Finset.sum_const, Finset.card_range, nsmul_one, map_zero, ← map_natCast (Ideal.Quotient.mk q), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow] at this
      exact absurd (m.isPrime.mem_of_pow_mem _ this) n
    · rw [map_zero, zmod_eq_natCast_of_primitiveRoot_pow_eq (z1 k) (n := 0) ((congrArg Subtype.val s).trans (pow_zero _).symm), Nat.cast_zero]
end ProPGrothendieck.KummerCharacters₂.E
