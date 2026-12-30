import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.PowersAndInverses
import Gln.AnabelianGeometry.Foundations.Curves.KummerRelation.ExactConstantsStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_mul_eq_one_add_mul_of_coprime (n u : ℕ) (hn : 0 < n) (hu : u ≠ 0) (h : Nat.Coprime u n) :
    ∃ w k : ℕ, w * u = 1 + n * k := by
  have : NeZero n := ⟨hn.ne'⟩
  set w := ((ZMod.unitOfCoprime u h)⁻¹ : (ZMod n)ˣ).val.val with hw
  have h1 : (((w + n) * u : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
    push_cast
    rw [hw, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    have := (ZMod.unitOfCoprime u h).inv_mul
    rwa [ZMod.coe_unitOfCoprime] at this
  have h2 : 1 ≡ (w + n) * u [MOD n] := ((ZMod.natCast_eq_natCast_iff _ _ _).1 h1).symm
  have h3 : 1 ≤ (w + n) * u := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h3).1 h2
  exact ⟨w + n, k, by omega⟩

theorem exists_pow_eq_pow_coprime_iff {F : Type} [Field F] (n u w k : ℕ) (hwu : w * u = 1 + n * k) (x : F)
    (hx : x ≠ 0) : (∃ c : F, c ^ n = x ^ u) ↔ (∃ c : F, c ^ n = x) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ^ w * (x ^ k)⁻¹, ?_⟩
    rw [mul_pow, ← pow_mul, mul_comm w n, pow_mul, hc, inv_pow, ← pow_mul, ← pow_mul,
      mul_comm u w, hwu, pow_add, pow_one, mul_comm k n]
    field_simp
  · rintro ⟨c, hc⟩
    exact ⟨c ^ u, by rw [← pow_mul, mul_comm, pow_mul, hc]⟩

theorem ne_zero_and_coprime_pow_of_not_dvd (l u a : ℕ) (hl : l.Prime) (hu : ¬ (l : ℤ) ∣ u) :
    u ≠ 0 ∧ Nat.Coprime u (l ^ a) := by
  have hu' : ¬ l ∣ u := fun h => hu (Int.natCast_dvd_natCast.2 h)
  refine ⟨fun h => hu' (h ▸ dvd_zero l), ?_⟩
  exact Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hu'))

end G
end PadicSections

end
