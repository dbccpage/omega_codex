import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfinitePowers.AdicProjection
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteExponent.DegreeResidues

noncomputable section

namespace PadicSections
namespace G

def profiniteOneAtPrime (l : ℕ) (hl : l.Prime) (a : ProfiniteInteger) : ProfiniteInteger :=
  ⟨fun m => a.1 m * (1 - (ProfiniteLAdicProjector.proj l hl).1 m) + (ProfiniteLAdicProjector.proj l hl).1 m, fun m n h => by
    rw [map_add, map_mul, map_sub, map_one, a.2 m n h, (ProfiniteLAdicProjector.proj l hl).2 m n h]⟩

theorem exists_prime_pow_dvd_orderOf_zmod_pow (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (j : ℕ) :
    ∃ b, 1 ≤ b ∧ 0 < orderOf (p : ZMod (l ^ b)) ∧ l ^ j ∣ orderOf (p : ZMod (l ^ b)) := by
  have hposAll : ∀ b, 0 < orderOf (p : ZMod (l ^ b)) := by
    intro b
    have : NeZero (l ^ b) := ⟨pow_ne_zero _ hl.ne_zero⟩
    have hcop : Nat.Coprime p (l ^ b) := Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl).2 hpl)
    rw [show (p : ZMod (l ^ b)) = ((ZMod.unitOfCoprime p hcop : (ZMod (l ^ b))ˣ) : ZMod (l ^ b)) from rfl,
      orderOf_units]
    exact orderOf_pos _
  suffices h : ∃ b, 1 ≤ b ∧ l ^ j ∣ orderOf (p : ZMod (l ^ b)) by
    obtain ⟨b, hb, hd⟩ := h
    exact ⟨b, hb, hposAll b, hd⟩
  by_contra hno
  push Not at hno
  set b := p ^ (l ^ j * (l - 1)) with hb
  have hb1 : 1 ≤ b := Nat.one_le_pow _ _ hp.pos
  have hnd := hno b hb1
  have : NeZero (l ^ b) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hcop : Nat.Coprime p (l ^ b) := Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl).2 hpl)
  set u : (ZMod (l ^ b))ˣ := ZMod.unitOfCoprime p hcop
  set o := orderOf (p : ZMod (l ^ b)) with ho
  have hou : o = orderOf u := by
    rw [ho, ← orderOf_units]; rfl
  have hopos : 0 < o := by rw [hou]; exact orderOf_pos u
  have hcard : o ∣ l ^ (b - 1) * (l - 1) := by
    rw [hou, ← Nat.totient_prime_pow hl (by omega), ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have hcompl : ordCompl[l] o ∣ l - 1 := by
    have hc : Nat.Coprime (ordCompl[l] o) (l ^ (b - 1)) :=
      Nat.Coprime.pow_right _ (Nat.coprime_ordCompl hl hopos.ne').symm
    exact hc.dvd_of_dvd_mul_left ((Nat.ordCompl_dvd o l).trans hcard)
  have hproj : ordProj[l] o < l ^ j := by
    by_contra hge
    push Not at hge
    apply hnd
    have h1 : l ^ j ∣ ordProj[l] o := by
      rw [Nat.pow_dvd_pow_iff_le_right hl.one_lt]
      exact (Nat.pow_le_pow_iff_right hl.one_lt).1 hge
    exact h1.trans (Nat.ordProj_dvd o l)
  have hle : o ≤ l ^ j * (l - 1) := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self o l]
    exact Nat.mul_le_mul hproj.le (Nat.le_of_dvd (by have := hl.two_le; omega) hcompl)
  have hpow : (p : ZMod (l ^ b)) ^ o = 1 := pow_orderOf_eq_one _
  have hdvd : l ^ b ∣ p ^ o - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 : 1 ≤ p ^ o := Nat.one_le_pow _ _ hp.pos
    rw [Nat.cast_sub h1, Nat.cast_pow, hpow, Nat.cast_one, sub_self]
  have hgt : 1 < p ^ o := Nat.one_lt_pow hopos.ne' hp.one_lt
  have h2 : l ^ b ≤ p ^ o - 1 := Nat.le_of_dvd (by omega) hdvd
  have h3 : p ^ o ≤ b := by rw [hb]; exact Nat.pow_le_pow_right hp.pos hle
  have h4 : b < l ^ b := Nat.lt_pow_self hl.one_lt
  omega

theorem profiniteOneAtPrime_mul_eq_natCast (l : ℕ) (hl : l.Prime) (a e : ProfiniteInteger) (n : ℕ)
    (hae : ∀ m : ℕ+, a.1 m * e.1 m = (n : ZMod m))
    (hel : ∀ j : ℕ, e.1 ⟨l ^ j, pow_pos hl.pos j⟩ = (n : ZMod (l ^ j))) :
    ∀ m : ℕ+, (profiniteOneAtPrime l hl a).1 m * e.1 m = (n : ZMod m) := by
  intro m
  set π := (ProfiniteLAdicProjector.proj l hl).1 m
  have hk : π * (e.1 m - n) = 0 := by
    rw [mul_comm]
    have hmn : ordProj[l] (m : ℕ) ∣ (m : ℕ) := Nat.ordProj_dvd _ _
    refine freeT8_zmod_kill hmn _ _ ?_ ?_
    · have hpos : 0 < ordProj[l] (m : ℕ) := pow_pos hl.pos _
      have hc : ZMod.castHom hmn (ZMod (ordProj[l] (m : ℕ))) (e.1 m) =
          e.1 ⟨ordProj[l] (m : ℕ), hpos⟩ := e.2 ⟨ordProj[l] (m : ℕ), hpos⟩ m hmn
      have hj : e.1 ⟨ordProj[l] (m : ℕ), hpos⟩ = ((n : ℕ) : ZMod (ordProj[l] (m : ℕ))) :=
        hel ((m : ℕ).factorization l)
      rw [map_sub, map_natCast, hc, hj, sub_self]
    · rw [show π = ((ProfiniteLAdicProjector.pN l m : ℕ) : ZMod m) from rfl]
      obtain ⟨t, ht⟩ := ProfiniteLAdicProjector.ordCompl_dvd_pN l m hl
      rw [ht, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self,
        ZMod.natCast_self, zero_mul]
  show (a.1 m * (1 - π) + π) * e.1 m = n
  have : (a.1 m * (1 - π) + π) * e.1 m = a.1 m * e.1 m * (1 - π) + π * e.1 m := by ring
  rw [this, hae]
  linear_combination hk

end G
end PadicSections
