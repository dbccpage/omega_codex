import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.Statements

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem exists_isPrimitiveRoot_of_natCast_mul_eq_one [IsAlgClosed A] (r : ℕ) (hs : ∃ s : ℕ, (r : A) * s = 1) :
    ∃ ζ : A, IsPrimitiveRoot ζ r := by
  have hNZ : NeZero (r : A) := ⟨by
    intro h0; obtain ⟨s, hs⟩ := hs; rw [h0, zero_mul] at hs; exact zero_ne_one hs⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot A r

theorem isProPrimeElement_fixes_rootsOfUnity [IsAlgClosed A] (r : ℕ) (hr : r.Prime)
    (hs : ∃ s : ℕ, (r : A) * s = 1) (z : GaloisClosureAutGroup E A) (hz : IsProPrimeElement r z) :
    ∀ w : A, w ^ r = 1 → z w = w := by
  have : NeZero r := ⟨hr.ne_zero⟩
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_natCast_mul_eq_one (A := A) r hs
  have hzr : (z ζ) ^ r = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨c, hcr, hc⟩ := hζ.eq_pow_of_pow_eq_one hzr
  have hpow : ∀ m : ℕ, (z ^ m) ζ = ζ ^ (c ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, AlgEquiv.mul_apply, ← hc, map_pow, ih, ← pow_mul, ← pow_succ]
  obtain ⟨n, hn⟩ := hz ζ
  rw [hpow] at hn
  set N := c ^ (r ^ n) with hN
  have hmod : ζ ^ (N % r) = ζ ^ 1 := by
    rw [pow_one]
    conv_rhs => rw [← hn, ← Nat.div_add_mod N r, pow_add, pow_mul, hζ.pow_eq_one, one_pow,
      one_mul]
  have h1 : N % r = 1 := hζ.pow_inj (Nat.mod_lt _ hr.pos) hr.one_lt hmod
  have hZ : ((c : ℕ) : ZMod r) = 1 := by
    have e1 : ((N : ℕ) : ZMod r) = (c : ZMod r) := by
      rw [hN, Nat.cast_pow, ZMod.pow_card_pow]
    have e2 : ((N : ℕ) : ZMod r) = 1 := by
      rw [← ZMod.natCast_mod, h1, Nat.cast_one]
    rw [← e1, e2]
  have hc1 : c = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' c 1 r).1 (by rw [hZ, Nat.cast_one])
    rwa [Nat.mod_eq_of_lt hcr, Nat.mod_eq_of_lt hr.one_lt] at this
  have hzζ : z ζ = ζ := by rw [← hc, hc1, pow_one]
  intro w hw
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hw
  rw [← hi, map_pow, hzζ]

end G
end PadicSections
