import Mathlib

namespace PadicSections
namespace G
namespace LiftingExponentPowSubOne

theorem val_pow_sub_one {l q : ℕ} (hl : l.Prime) (hq : 1 < q) (hlq : l ∣ q - 1)
    (h4 : l = 2 → 4 ∣ q - 1) {d : ℕ} (hd : d ≠ 0) :
    padicValNat l (q ^ d - 1) = padicValNat l (q - 1) + padicValNat l d := by
  have : Fact l.Prime := ⟨hl⟩
  have hx : ¬ l ∣ q := by
    intro h
    have h1 : l ∣ q - (q - 1) := Nat.dvd_sub h hlq
    rw [Nat.sub_sub_self hq.le] at h1
    exact hl.one_lt.ne' (Nat.dvd_one.mp h1)
  rcases hl.eq_two_or_odd' with rfl | hodd
  · have h4' := h4 rfl
    have e := Int.two_pow_sub_pow' (x := (q : ℤ)) (y := 1) d (by
      have : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by push_cast [Nat.cast_sub hq.le]; ring
      rw [← this]; exact_mod_cast h4') (by exact_mod_cast hx)
    have hqd : 1 < q ^ d := Nat.one_lt_pow hd hq
    have c1 : ((q ^ d - 1 : ℕ) : ℤ) = (q : ℤ) ^ d - 1 ^ d := by
      push_cast [Nat.cast_sub hqd.le]; ring
    have c2 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by push_cast [Nat.cast_sub hq.le]; ring
    rw [← c1, ← c2] at e
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.natCast_emultiplicity,
      Int.natCast_emultiplicity, Int.natCast_emultiplicity] at e
    rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add]
    rw [padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt hqd),
      padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt hq), padicValNat_eq_emultiplicity hd]
    exact_mod_cast e
  · simpa using padicValNat.pow_sub_pow (p := l) hodd hq hlq hx hd

theorem val_eq {l q b : ℕ} (hl : l.Prime) (hq : 1 < q) (hb : l ^ b ∣ q - 1)
    (hb' : ¬ l ^ (b + 1) ∣ q - 1) : padicValNat l (q - 1) = b := by
  have : Fact l.Prime := ⟨hl⟩
  have h0 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq
  have h1 := (padicValNat_dvd_iff_le h0).mp hb
  have h2 : ¬ b + 1 ≤ padicValNat l (q - 1) := fun h => hb' ((padicValNat_dvd_iff_le h0).mpr h)
  omega

theorem not_dvd_of {l q b d : ℕ} (hl : l.Prime) (hq : 1 < q) (b1 : 1 ≤ b) (h2 : l = 2 → 2 ≤ b)
    (hb : l ^ b ∣ q - 1) (hb' : ¬ l ^ (b + 1) ∣ q - 1) (hd : d ≠ 0)
    (hnd : ¬ l ^ (b + 1) ∣ q ^ d - 1) : ¬ l ∣ d := by
  have : Fact l.Prime := ⟨hl⟩
  intro hld
  apply hnd
  have hlq : l ∣ q - 1 := (dvd_pow_self l (by omega)).trans hb
  have h4 : l = 2 → 4 ∣ q - 1 := fun h => by
    subst h; exact (pow_dvd_pow 2 (h2 rfl)).trans hb
  have e := val_pow_sub_one hl hq hlq h4 hd
  rw [val_eq hl hq hb hb'] at e
  have hv : 1 ≤ padicValNat l d := one_le_padicValNat_of_dvd hd hld
  have hqd : q ^ d - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hd hq)
  exact (padicValNat_dvd_iff_le hqd).mpr (by omega)

theorem modEq_of {l q b d d' : ℕ} (hl : l.Prime) (hq : 1 < q) (b1 : 1 ≤ b)
    (h2 : l = 2 → 2 ≤ b) (hb : l ^ b ∣ q - 1) (hb' : ¬ l ^ (b + 1) ∣ q - 1)
    (hdd : q ^ d ≡ q ^ d' [MOD l ^ (2 * b)]) : d ≡ d' [MOD l ^ b] := by
  have : Fact l.Prime := ⟨hl⟩
  have hlq : l ∣ q - 1 := (dvd_pow_self l (by omega)).trans hb
  have h4 : l = 2 → 4 ∣ q - 1 := fun h => by
    subst h; exact (pow_dvd_pow 2 (h2 rfl)).trans hb
  have hx : ¬ l ∣ q := by
    intro h
    have h1 : l ∣ q - (q - 1) := Nat.dvd_sub h hlq
    rw [Nat.sub_sub_self hq.le] at h1
    exact hl.one_lt.ne' (Nat.dvd_one.mp h1)
  have key : ∀ d d' : ℕ, d ≤ d' → q ^ d ≡ q ^ d' [MOD l ^ (2 * b)] → d ≡ d' [MOD l ^ b] := by
    intro d d' hle h
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; rfl
    have hm : l ^ (2 * b) ∣ q ^ d * (q ^ e - 1) := by
      have := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_right (by omega) hle)).mp h
      rw [pow_add, ← Nat.mul_sub_one] at this
      exact this
    have hcop : Nat.Coprime (l ^ (2 * b)) (q ^ d) :=
      Nat.Coprime.pow _ _ ((hl.coprime_iff_not_dvd).mpr hx)
    have hm2 : l ^ (2 * b) ∣ q ^ e - 1 := hcop.dvd_of_dvd_mul_left hm
    have hqe : q ^ e - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow he.ne' hq)
    have v := (padicValNat_dvd_iff_le hqe).mp hm2
    rw [val_pow_sub_one hl hq hlq h4 he.ne', val_eq hl hq hb hb'] at v
    have hle2 : b ≤ padicValNat l e := by omega
    have hde : l ^ b ∣ e := (padicValNat_dvd_iff_le he.ne').mpr hle2
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simpa using hde)
  rcases le_total d d' with h | h
  · exact key d d' h hdd
  · exact (key d' d h hdd.symm).symm

end LiftingExponentPowSubOne
end G
end PadicSections
