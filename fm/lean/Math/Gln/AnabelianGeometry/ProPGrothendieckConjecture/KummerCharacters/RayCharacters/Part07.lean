import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part07

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂.E
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles Module
open scoped Pointwise commutatorElement
theorem exists_primitiveRoot_pow_succ_pow_eq {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (k : ℕ) (ζ : {z : Ω // IsPrimitiveRoot z (p ^ k)}) :
    ∃ ξ : {z : Ω // IsPrimitiveRoot z (p ^ (k + 1))}, ξ.1 ^ p = ζ.1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨ζ, h⟩ := ζ
  cases k with
  | zero =>
    have : NeZero (p ^ (0 + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨ξ, a⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ (0 + 1))
    exact ⟨⟨ξ, a⟩, by simpa using a.pow_eq_one.trans h.pow_eq_one.symm⟩
  | succ k =>
    obtain ⟨ξ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ζ hp.pos
    refine ⟨⟨ξ, ?_⟩, rfl⟩
    rw [← orderOf_eq_prime_pow (x := ξ) (by rw [pow_succ', pow_mul]; exact h.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hp.ne_zero) (Nat.pow_lt_pow_right hp.one_lt k.lt_succ_self))
      (by rw [pow_succ', pow_mul]; exact h.pow_eq_one)]
    exact IsPrimitiveRoot.orderOf ξ
theorem KX_holds : KX := by
  intro p _ Ω _ _ _ _
  have hp : p.Prime := Fact.out
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have : ∀ i, NeZero (p ^ i) := fun i => ⟨pow_ne_zero _ hp.ne_zero⟩
  choose s hs using exists_primitiveRoot_pow_succ_pow_eq (p := p) (Ω := Ω)
  let ζ : ∀ k, {z : Ω // IsPrimitiveRoot z (p ^ k)} := fun k => Nat.rec ⟨1, by simp⟩ s k
  have z : ∀ k, (ζ (k + 1)).1 ^ p = (ζ k).1 := fun k => hs k _
  have key : ∀ (x : Ω) (g : Ω ≃ₐ[ℚ] Ω), ∃ c : ℤ_[p], x ≠ 0 → cy p ℚ Ω g = 1 → g x = x → ∀ k (ρ : Ω), ρ ^ p ^ k = x → g ρ = (ζ k).1 ^ (PadicInt.toZModPow k c).val * ρ := by
    intro x g
    by_cases h : x ≠ 0 ∧ cy p ℚ Ω g = 1 ∧ g x = x
    swap
    · exact ⟨0, fun a b c => (h ⟨a, b, c⟩).elim⟩
    obtain ⟨h0, h1, h2⟩ := h
    obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => PadicInt.toZModPow (p := p) k ⁻¹' {a | ∀ ρ : Ω, ρ ^ p ^ k = x → g ρ = (ζ k).1 ^ a.val * ρ}) (fun k c h ρ e => by
        obtain ⟨τ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ρ hp.pos
        rw [map_pow, h τ (by rw [pow_succ', pow_mul, e]), mul_pow, pow_right_comm, z, ← PadicInt.cast_toZModPow k (k + 1) k.le_succ, ZMod.cast_eq_val, ZMod.val_natCast,
          ← pow_eq_pow_mod _ (ζ k).2.pow_eq_one])
      (fun k => by
        obtain ⟨τ, e⟩ := IsAlgClosed.exists_pow_nat_eq x (pow_pos hp.pos k)
        have t0 : τ ≠ 0 := fun a => h0 (by rw [← e, a, zero_pow (NeZero.ne _)])
        obtain ⟨i, i1, i2⟩ := (ζ k).2.eq_pow_of_pow_eq_one (ξ := g τ / τ) (by rw [div_pow, ← map_pow, e, h2, div_self h0])
        refine ⟨i, fun ρ r => ?_⟩
        obtain ⟨j, -, j2⟩ := (ζ k).2.eq_pow_of_pow_eq_one (ξ := ρ / τ) (by rw [div_pow, e, r, div_self h0])
        obtain rfl := (eq_div_iff t0).1 j2
        rw [map_natCast, ZMod.val_cast_of_lt i1, map_mul, map_pow, fixes_primitiveRoot_of_cyclotomicCharacter_eq_one p ℚ Ω g h1 k _ (ζ k).2, ← (eq_div_iff t0).1 i2]; ring)
      (IsClosed.isCompact ⟨isLocallyConstant_toZModPow₉ 0 _ᶜ⟩) fun k => ⟨isLocallyConstant_toZModPow₉ k _ᶜ⟩
    exact ⟨c, fun _ _ _ k => Set.mem_iInter.1 hc k⟩
  choose κ hκ using key
  exact ⟨κ, fun k => ⟨_, (ζ k).2, fun ρ g a b c => hκ _ g (pow_ne_zero _ a) b c k ρ rfl⟩⟩
end ProPGrothendieck.KummerCharacters₂.E
