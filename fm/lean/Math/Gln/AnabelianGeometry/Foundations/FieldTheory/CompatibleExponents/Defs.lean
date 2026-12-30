import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusIteratePowers

variable {L : Type} [Field L]

theorem pow_iter (b : ℕ) (x : L) (M : ℕ) (h : x ^ (b ^ M) = x) (k : ℕ) :
    x ^ (b ^ (M * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem pow_shift (b : ℕ) (x : L) (M : ℕ) (h : x ^ (b ^ M) = x) (k r : ℕ) :
    x ^ (b ^ (M * k + r)) = x ^ (b ^ r) := by
  rw [pow_add, pow_mul, pow_iter b x M h k]

theorem pow_modEq (b : ℕ) (x : L) (M : ℕ) (h : x ^ (b ^ M) = x) (a c : ℕ)
    (hac : a % M = c % M) : x ^ (b ^ a) = x ^ (b ^ c) := by
  rw [← Nat.div_add_mod a M, ← Nat.div_add_mod c M, pow_shift b x M h, pow_shift b x M h, hac]

end FrobeniusIteratePowers
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusIteratePowers

def Compat (la : (n : ℕ) → ZMod n) : Prop :=
  ∀ m n, 1 ≤ n → m ∣ n → (ZMod.cast (la n) : ZMod m) = la m

theorem val_mod {la : (n : ℕ) → ZMod n} (hc : Compat la) {m n : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hmn : m ∣ n) : (la n).val % m = (la m).val := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have h := hc m n hn hmn
  rw [ZMod.cast_eq_val] at h
  rw [← h, ZMod.val_natCast]

theorem exp_mod {la : (n : ℕ) → ZMod n} (hc : Compat la) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hMN : M ∣ N) : (N - (la N).val) % M = (M - (la M).val) % M := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  have hv : (la N).val < N := ZMod.val_lt _
  have hw : (la M).val < M := ZMod.val_lt _
  have hvm := val_mod hc hN hM hMN
  have hdm := Nat.div_add_mod (la N).val M
  rw [hvm] at hdm
  obtain ⟨t, ht⟩ := hMN
  have key : ((M : ℤ)) ∣ ((M - (la M).val : ℕ) : ℤ) - ((N - (la N).val : ℕ) : ℤ) := by
    rw [Nat.cast_sub hw.le, Nat.cast_sub hv.le]
    refine ⟨1 - t + ((la N).val / M : ℕ), ?_⟩
    have h1 : ((la N).val : ℤ) = (M : ℤ) * (((la N).val / M : ℕ) : ℤ) + ((la M).val : ℤ) := by
      exact_mod_cast hdm.symm
    have h2 : (N : ℤ) = (M : ℤ) * (t : ℤ) := by exact_mod_cast ht
    rw [h1, h2]; ring
  exact (Nat.modEq_iff_dvd.mpr key)

end FrobeniusIteratePowers
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusIteratePowers

variable {L : Type} [Field L]

def Per (q : ℕ) : Set L := {x | ∃ M, 1 ≤ M ∧ x ^ (q ^ M) = x}

open Classical in
def phi (q : ℕ) (la : (n : ℕ) → ZMod n) (x : L) : L :=
  if h : ∃ M, 1 ≤ M ∧ x ^ (q ^ M) = x then x ^ (q ^ (Nat.find h - (la (Nat.find h)).val)) else x

variable {q : ℕ} {la : (n : ℕ) → ZMod n}

theorem phi_eq (hc : Compat la) {x : L} {M : ℕ} (hM : 1 ≤ M) (hx : x ^ (q ^ M) = x) :
    phi q la x = x ^ (q ^ (M - (la M).val)) := by
  classical
  have h : ∃ M, 1 ≤ M ∧ x ^ (q ^ M) = x := ⟨M, hM, hx⟩
  rw [phi, dif_pos h]
  have h0 := Nat.find_spec h
  have hM3 : 1 ≤ Nat.find h * M := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  rw [pow_modEq q x (Nat.find h) h0.2 _ ((Nat.find h * M) - (la (Nat.find h * M)).val)
    ((exp_mod hc h0.1 hM3 (dvd_mul_right _ _)).symm)]
  exact pow_modEq q x M hx _ _ (exp_mod hc hM hM3 (dvd_mul_left _ _))

theorem per_pow {x : L} {M : ℕ} (hx : x ^ (q ^ M) = x) (e : ℕ) :
    (x ^ (q ^ e)) ^ (q ^ M) = x ^ (q ^ e) := by
  rw [← pow_mul, mul_comm, pow_mul, hx]

theorem phi_pow (hc : Compat la) {u : L} {m : ℕ} (hm : 1 ≤ m) (hu : u ^ (q ^ m) = u) :
    phi q la (u ^ (q ^ (la m).val)) = u := by
  have : NeZero m := ⟨by omega⟩
  have hv : (la m).val < m := ZMod.val_lt _
  rw [phi_eq hc hm (per_pow hu _), ← pow_mul, ← pow_add, Nat.add_sub_cancel' hv.le, hu]

theorem phi_inv (hc : Compat la) {x : L} {M : ℕ} (hM : 1 ≤ M) (hx : x ^ (q ^ M) = x) :
    phi q la x ^ (q ^ (la M).val) = x := by
  have : NeZero M := ⟨by omega⟩
  have hv : (la M).val < M := ZMod.val_lt _
  rw [phi_eq hc hM hx, ← pow_mul, ← pow_add, Nat.sub_add_cancel hv.le, hx]

theorem per_common {x y : L} {Mx My : ℕ} (hx : x ^ (q ^ Mx) = x) (hy : y ^ (q ^ My) = y) :
    x ^ (q ^ (Mx * My)) = x ∧ y ^ (q ^ (Mx * My)) = y :=
  ⟨pow_iter q x Mx hx My, by rw [mul_comm]; exact pow_iter q y My hy Mx⟩

theorem phi_mul (hc : Compat la) {x y : L} (hx : x ∈ Per (L := L) q) (hy : y ∈ Per (L := L) q) :
    phi q la (x * y) = phi q la x * phi q la y := by
  obtain ⟨Mx, hMx, hx⟩ := hx
  obtain ⟨My, hMy, hy⟩ := hy
  obtain ⟨h1, h2⟩ := per_common hx hy
  have hM : 1 ≤ Mx * My := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h3 : (x * y) ^ (q ^ (Mx * My)) = x * y := by rw [mul_pow, h1, h2]
  rw [phi_eq hc hM h1, phi_eq hc hM h2, phi_eq hc hM h3, mul_pow]

theorem phi_add (hc : Compat la) (p f : ℕ) [Fact p.Prime] [CharP L p] (hq : q = p ^ f)
    {x y : L} (hx : x ∈ Per (L := L) q) (hy : y ∈ Per (L := L) q) :
    phi q la (x + y) = phi q la x + phi q la y := by
  obtain ⟨Mx, hMx, hx⟩ := hx
  obtain ⟨My, hMy, hy⟩ := hy
  obtain ⟨h1, h2⟩ := per_common hx hy
  have hM : 1 ≤ Mx * My := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hfr : ∀ e : ℕ, (x + y) ^ (q ^ e) = x ^ (q ^ e) + y ^ (q ^ e) := by
    intro e; rw [hq, ← pow_mul]; exact add_pow_char_pow (R := L) x y p (f * e)
  have h3 : (x + y) ^ (q ^ (Mx * My)) = x + y := by rw [hfr, h1, h2]
  rw [phi_eq hc hM h1, phi_eq hc hM h2, phi_eq hc hM h3, hfr]

theorem phi_one (hc : Compat la) : phi q la (1 : L) = 1 := by
  rw [phi_eq (M := 1) hc le_rfl (one_pow _), one_pow]

theorem phi_bijOn (hc : Compat la) : Set.BijOn (phi q la) (Per (L := L) q) (Per (L := L) q) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨M, hM, hx⟩
    exact ⟨M, hM, by rw [phi_eq hc hM hx]; exact per_pow hx _⟩
  · rintro x ⟨Mx, hMx, hx⟩ y ⟨My, hMy, hy⟩ hxy
    obtain ⟨h1, h2⟩ := per_common hx hy
    have hM : 1 ≤ Mx * My := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    rw [← phi_inv hc hM h1, ← phi_inv hc hM h2, hxy]
  · rintro z ⟨M, hM, hz⟩
    exact ⟨z ^ (q ^ (la M).val), ⟨M, hM, per_pow hz _⟩, phi_pow hc hM hz⟩

end FrobeniusIteratePowers
end G
end PadicSections
