import Mathlib

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

theorem orderOf_zmod_pow_dvd (p l : ℕ) {b1 b : ℕ} (h : b1 ≤ b) :
    orderOf (p : ZMod (l ^ b1)) ∣ orderOf (p : ZMod (l ^ b)) := by
  have hf := ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ b1))
  have := orderOf_map_dvd (ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ b1))).toMonoidHom (p : ZMod (l ^ b))
  simpa using this

theorem orderOf_zmod_pow_pos (p l b : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) :
    0 < orderOf (p : ZMod (l ^ b)) := by
  have hcop : Nat.Coprime p (l ^ b) := ((Nat.coprime_primes hp hl).2 hpl).pow_right b
  have : NeZero (l ^ b) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hu : ((ZMod.unitOfCoprime p hcop : (ZMod (l ^ b))ˣ) : ZMod (l ^ b)) = (p : ZMod (l ^ b)) := rfl
  rw [← hu, orderOf_units]
  exact orderOf_pos _

theorem pow_le_pow_orderOf_zmod (p l b : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) :
    l ^ b ≤ p ^ orderOf (p : ZMod (l ^ b)) := by
  set o := orderOf (p : ZMod (l ^ b))
  have ho := orderOf_zmod_pow_pos p l b hp hl hpl
  have h1 : ((p ^ o : ℕ) : ZMod (l ^ b)) = ((1 : ℕ) : ZMod (l ^ b)) := by
    push_cast; exact pow_orderOf_eq_one _
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  by_contra hlt
  push Not at hlt
  rw [Nat.mod_eq_of_lt hlt] at h1
  have h2 : 2 ≤ p ^ o := le_trans hp.two_le (Nat.le_self_pow ho.ne' p)
  have h3 : 1 % l ^ b ≤ 1 := Nat.mod_le 1 _
  omega

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
