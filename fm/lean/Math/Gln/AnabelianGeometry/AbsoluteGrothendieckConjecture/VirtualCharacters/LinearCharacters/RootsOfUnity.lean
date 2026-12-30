import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.FiniteGroupStatements

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.LinearCharacters
open AbsoluteGrothendieck.VirtualCharacterLemmas
noncomputable section

variable {l : ℕ} [Fact l.Prime]

theorem ne_zero_l : l ≠ 0 := (Fact.out : l.Prime).ne_zero

theorem ex_zero : ex l 0 = 1 := AddChar.map_zero_eq_one _

theorem ex_add (a b : ZMod l) : ex l (a + b) = ex l a * ex l b := AddChar.map_add_eq_mul _ _ _

theorem zmodExp_natCast_mul (j : ℕ) (x : ZMod l) : ex l (j * x) = ex l x ^ j := by
  rw [← nsmul_eq_mul]; exact AddChar.map_nsmul_eq_pow _ _ _

theorem ex_pow_l (x : ZMod l) : ex l x ^ l = 1 := by
  rw [← zmodExp_natCast_mul, ZMod.natCast_self, zero_mul, ex_zero]

theorem ex_inj : Function.Injective (ex l) := by
  have : NeZero l := ⟨ne_zero_l⟩
  exact ZMod.injective_stdAddChar

theorem norm_ex (x : ZMod l) : ‖ex l x‖ = 1 := by
  rw [ex, ZMod.stdAddChar_apply]; exact Circle.norm_coe _

theorem ex_one_prim : IsPrimitiveRoot (ex l 1) l := by
  have : NeZero l := ⟨ne_zero_l⟩
  have h := ZMod.stdAddChar_coe (N := l) 1
  simp only [Int.cast_one, mul_one] at h
  rw [ex, h]
  exact Complex.isPrimitiveRoot_exp l ne_zero_l

theorem ex_surj {z : ℂ} (hz : z ^ l = 1) : ∃ t : ZMod l, ex l t = z := by
  obtain ⟨i, -, hi⟩ := ex_one_prim.eq_pow_of_pow_eq_one hz
  exact ⟨i, by rw [← hi, ← zmodExp_natCast_mul, mul_one]⟩

end
end AbsoluteGrothendieck.VirtualCharacterLemmas.LinearCharacters
