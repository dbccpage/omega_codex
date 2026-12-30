import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

noncomputable section
namespace PadicSections
namespace G
namespace ConstantElementsSubfield

variable {Om : Type} [Field Om]

theorem pow_iter {N : ℕ} {x : Om} (h : x ^ N = x) : ∀ k : ℕ, x ^ (N ^ k) = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, h]

theorem common {N a b : ℕ} {x y : Om} (hx : x ^ (N ^ a) = x) (hy : y ^ (N ^ b) = y) :
    x ^ (N ^ (a * b)) = x ∧ y ^ (N ^ (a * b)) = y := by
  constructor
  · rw [pow_mul]; exact pow_iter hx b
  · rw [mul_comm, pow_mul]; exact pow_iter hy a

end ConstantElementsSubfield
end G
end PadicSections

namespace PadicSections
namespace G
namespace ConstantElementsSubfield

variable (ka Om : Type) [Field ka] [Finite ka] [Field Om] [CharP Om (ringChar ka)]

theorem card_eq : ∃ r : ℕ, (ringChar ka).Prime ∧ Nat.card ka = ringChar ka ^ r ∧ 1 ≤ Nat.card ka := by
  have := Fintype.ofFinite ka
  obtain ⟨n, hp, hc⟩ := FiniteField.card ka (ringChar ka)
  refine ⟨n, hp, by rw [Nat.card_eq_fintype_card, hc], ?_⟩
  rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos

variable {ka Om}

theorem add_pow_card_pow (n : ℕ) (x y : Om) :
    (x + y) ^ (Nat.card ka ^ n) = x ^ (Nat.card ka ^ n) + y ^ (Nat.card ka ^ n) := by
  obtain ⟨r, hp, hc, -⟩ := card_eq ka
  have := Fact.mk hp
  rw [hc, ← pow_mul]
  exact add_pow_char_pow x y _ _

theorem sub_pow_card_pow (n : ℕ) (x y : Om) :
    (x - y) ^ (Nat.card ka ^ n) = x ^ (Nat.card ka ^ n) - y ^ (Nat.card ka ^ n) := by
  obtain ⟨r, hp, hc, -⟩ := card_eq ka
  have := Fact.mk hp
  rw [hc, ← pow_mul]
  exact sub_pow_char_pow x y _

variable (ka Om)

def cSub : Subfield Om where
  carrier := constSet ka Om
  zero_mem' := ⟨1, le_rfl, by
    obtain ⟨-, -, -, h1⟩ := card_eq ka
    exact zero_pow (by positivity)⟩
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    obtain ⟨h1, h2⟩ := common hx hy
    exact ⟨a * b, Nat.one_le_iff_ne_zero.mpr (by positivity), by rw [add_pow_card_pow, h1, h2]⟩
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    obtain ⟨h1, h2⟩ := common hx hy
    exact ⟨a * b, Nat.one_le_iff_ne_zero.mpr (by positivity), by rw [mul_pow, h1, h2]⟩
  neg_mem' := by
    rintro x ⟨a, ha, hx⟩
    refine ⟨a, ha, ?_⟩
    have := sub_pow_card_pow (ka := ka) a 0 x
    rw [zero_sub, hx] at this
    rw [this, zero_pow, zero_sub]
    obtain ⟨-, -, -, h1⟩ := card_eq ka
    positivity
  inv_mem' := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [inv_pow, hx]⟩

theorem mem_cSub (x : Om) : x ∈ cSub ka Om ↔ x ∈ constSet ka Om := Iff.rfl

end ConstantElementsSubfield
end G
end PadicSections

end
