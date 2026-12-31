import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O

theorem kummerCyclicCover_generator_ne_zero {l : ℕ} {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] (hl : l.Prime)
    (c : KummerCyclicCover (k := k) (F := F) l E) : c.y ≠ 0 := by
  intro h
  have h1 : (⊥ : Subalgebra F E) = ⊤ := by
    rw [← c.gen, h]
    simp
  have h2 := Subalgebra.bot_eq_top_iff_finrank_eq_one.1 h1
  rw [c.deg] at h2
  exact hl.one_lt.ne' h2

theorem BSplitB_csmul {p : ℕ} {k E : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E]
    (hp : p.Prime) (C : KaehlerDifferential k E →+ KaehlerDifferential k E) (hC : IsCartier p C)
    (a : k) (ω : KaehlerDifferential k E) : ∃ b : k, C (a • ω) = b • C ω := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
  refine ⟨b, ?_⟩
  have e1 : a • ω = (algebraMap k E b) ^ p • ω := by
    rw [← map_pow, hb, algebraMap_smul]
  rw [e1, hC.semi, algebraMap_smul]

theorem BSplitB_idx {p l j : ℕ} (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (hj0 : 0 < j)
    (hjl : j < l) : ∃ j' a : ℕ, 0 < j' ∧ j' < l ∧ p * j' = j + l * a := by
  haveI : Fact l.Prime := ⟨hl⟩
  have hpz : (p : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 hd)
  set u : ZMod l := (j : ZMod l) * (p : ZMod l)⁻¹ with hu
  have hmul : ((p * u.val : ℕ) : ZMod l) = (j : ZMod l) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hu, mul_comm (j : ZMod l), ← mul_assoc,
      mul_inv_cancel₀ hpz, one_mul]
  have hmod : p * u.val % l = j := by
    have := (ZMod.natCast_eq_natCast_iff' (p * u.val) j l).1 hmul
    rw [this, Nat.mod_eq_of_lt hjl]
  refine ⟨u.val, p * u.val / l, ?_, ZMod.val_lt u, ?_⟩
  · rcases Nat.eq_zero_or_pos u.val with h | h
    · rw [h, mul_zero, Nat.zero_mod] at hmod; omega
    · exact h
  · have := Nat.div_add_mod (p * u.val) l
    rw [hmod] at this
    linarith

end G
end PadicSections
