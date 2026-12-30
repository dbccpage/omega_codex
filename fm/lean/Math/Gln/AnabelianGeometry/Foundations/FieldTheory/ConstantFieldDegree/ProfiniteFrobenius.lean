import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

noncomputable section

namespace PadicSections
namespace G
namespace ProfiniteFrobeniusOnConstants

variable {L : Type} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]

theorem pow_shift {x : L} {n : ℕ} (hx : x ^ (p ^ n) = x) (j : ℕ) :
    x ^ (p ^ (j + n)) = x ^ (p ^ j) := by
  rw [pow_add, pow_mul, ← pow_mul, mul_comm, pow_mul, hx]

theorem pow_shift_mul {x : L} {n : ℕ} (hx : x ^ (p ^ n) = x) (j m : ℕ) :
    x ^ (p ^ (j + n * m)) = x ^ (p ^ j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show j + n * (m + 1) = (j + n * m) + n by ring, pow_shift p hx, ih]

theorem pow_mod {x : L} {n : ℕ} (hx : x ^ (p ^ n) = x) (j : ℕ) :
    x ^ (p ^ j) = x ^ (p ^ (j % n)) := by
  conv_lhs => rw [← Nat.mod_add_div j n]
  exact pow_shift_mul p hx _ _

theorem pow_mul_fix {x : L} {n : ℕ} (hx : x ^ (p ^ n) = x) (m : ℕ) :
    x ^ (p ^ (n * m)) = x := by
  have := pow_shift_mul p hx 0 m
  simpa using this

def kF : Subfield L where
  carrier := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}
  mul_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
    rw [mul_pow, pow_mul_fix p hx, mul_comm n m, pow_mul_fix p hy]
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' := by
    rintro x y ⟨n, hn, hx⟩ ⟨m, hm, hy⟩
    refine ⟨n * m, Nat.one_le_iff_ne_zero.2 (by positivity), ?_⟩
    rw [add_pow_char_pow, pow_mul_fix p hx, mul_comm n m, pow_mul_fix p hy]
  zero_mem' := ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩
  neg_mem' := by
    rintro x ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    have := sub_pow_char_pow (0 : L) x (p := p) (n := n)
    simpa [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero), hx] using this
  inv_mem' := by
    rintro x ⟨n, hn, hx⟩
    exact ⟨n, hn, by rw [inv_pow, hx]⟩

end ProfiniteFrobeniusOnConstants
end G
end PadicSections

namespace PadicSections
namespace G
namespace ProfiniteFrobeniusOnConstants

variable {L : Type} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]

theorem pow_res_dvd (a : ProfiniteInteger) {x : L} (d e : ℕ+) (hde : (d : ℕ) ∣ e) (hx : x ^ (p ^ (d : ℕ)) = x) :
    x ^ (p ^ (a.1 e).val) = x ^ (p ^ (a.1 d).val) := by
  have h1 : ZMod.castHom hde (ZMod d) (a.1 e) = a.1 d := a.2 d e hde
  have h2 : (a.1 d).val = (a.1 e).val % d := by
    rw [← h1, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  rw [h2, ← pow_mod p hx]

theorem pow_res_eq (a : ProfiniteInteger) {x : L} (n m : ℕ+) (hn : x ^ (p ^ (n : ℕ)) = x)
    (hm : x ^ (p ^ (m : ℕ)) = x) : x ^ (p ^ (a.1 n).val) = x ^ (p ^ (a.1 m).val) := by
  rw [← pow_res_dvd p a n (n * m) (by simp) hn, ← pow_res_dvd p a m (n * m) (by simp) hm]

open Classical in
def profiniteFrobeniusPow (a : ProfiniteInteger) (x : L) : L :=
  if h : x ∈ kF (L := L) p then x ^ (p ^ (a.1 ⟨h.choose, h.choose_spec.1⟩).val) else x

theorem profiniteFrobeniusPow_eq_pow (a : ProfiniteInteger) {x : L} (n : ℕ+) (hn : x ^ (p ^ (n : ℕ)) = x) :
    profiniteFrobeniusPow p a x = x ^ (p ^ (a.1 n).val) := by
  have hk : x ∈ kF (L := L) p := ⟨n, n.2, hn⟩
  rw [profiniteFrobeniusPow, dif_pos hk]
  exact pow_res_eq p a _ n hk.choose_spec.2 hn

theorem profiniteFrobeniusPow_mem (a : ProfiniteInteger) {x : L} (hx : x ∈ kF (L := L) p) : profiniteFrobeniusPow p a x ∈ kF (L := L) p := by
  obtain ⟨n, hn, h⟩ := hx
  rw [profiniteFrobeniusPow_eq_pow p a ⟨n, hn⟩ h]
  exact pow_mem (show x ∈ kF (L := L) p from ⟨n, hn, h⟩) _

def sig (a : ProfiniteInteger) : kF (L := L) p →+* kF (L := L) p where
  toFun x := (⟨profiniteFrobeniusPow p a (x : L), profiniteFrobeniusPow_mem p a x.2⟩ : kF (L := L) p)
  map_one' := by
    apply Subtype.ext
    simp [profiniteFrobeniusPow_eq_pow p a 1 (by simp : (1 : L) ^ (p ^ ((1 : ℕ+) : ℕ)) = 1)]
  map_mul' := by
    rintro ⟨x, n, hn, hx⟩ ⟨y, m, hm, hy⟩
    apply Subtype.ext
    let N : ℕ+ := ⟨n, hn⟩ * ⟨m, hm⟩
    have hxN : x ^ (p ^ (N : ℕ)) = x := pow_mul_fix p hx m
    have hyN : y ^ (p ^ (N : ℕ)) = y := by
      show y ^ (p ^ (n * m)) = y
      rw [mul_comm]; exact pow_mul_fix p hy n
    have hxyN : (x * y) ^ (p ^ (N : ℕ)) = x * y := by rw [mul_pow, hxN, hyN]
    simp only [Subfield.coe_mul]
    rw [profiniteFrobeniusPow_eq_pow p a N hxyN, profiniteFrobeniusPow_eq_pow p a N hxN, profiniteFrobeniusPow_eq_pow p a N hyN, mul_pow]
  map_zero' := by
    apply Subtype.ext
    simp [profiniteFrobeniusPow_eq_pow p a 1 (by simp [(Fact.out : p.Prime).ne_zero] : (0 : L) ^ (p ^ ((1 : ℕ+) : ℕ)) = 0),
      (Fact.out : p.Prime).ne_zero]
  map_add' := by
    rintro ⟨x, n, hn, hx⟩ ⟨y, m, hm, hy⟩
    apply Subtype.ext
    let N : ℕ+ := ⟨n, hn⟩ * ⟨m, hm⟩
    have hxN : x ^ (p ^ (N : ℕ)) = x := pow_mul_fix p hx m
    have hyN : y ^ (p ^ (N : ℕ)) = y := by
      show y ^ (p ^ (n * m)) = y
      rw [mul_comm]; exact pow_mul_fix p hy n
    have hxyN : (x + y) ^ (p ^ (N : ℕ)) = x + y := by rw [add_pow_char_pow, hxN, hyN]
    simp only [Subfield.coe_add]
    rw [profiniteFrobeniusPow_eq_pow p a N hxyN, profiniteFrobeniusPow_eq_pow p a N hxN, profiniteFrobeniusPow_eq_pow p a N hyN, add_pow_char_pow]

theorem sig_apply (a : ProfiniteInteger) (x : kF (L := L) p) : (sig p a x : L) = profiniteFrobeniusPow p a (x : L) := rfl

end ProfiniteFrobeniusOnConstants
end G
end PadicSections
