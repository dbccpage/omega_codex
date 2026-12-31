import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.RootCardinality

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPowersModEq

open Polynomial

variable {F : Type} [Field F] {p : ℕ}

theorem pow_iter {c : F} {n : ℕ} (h : c ^ (p ^ n) = c) (q : ℕ) : c ^ (p ^ (n * q)) = c := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem pow_mod {c : F} {n : ℕ} (h : c ^ (p ^ n) = c) (i : ℕ) : c ^ (p ^ i) = c ^ (p ^ (i % n)) := by
  conv_lhs => rw [← Nat.div_add_mod i n, pow_add, pow_mul, pow_iter h]

theorem frob_inj [CharP F p] (hp : p.Prime) {x y : F} (k : ℕ) (h : x ^ (p ^ k) = y ^ (p ^ k)) :
    x = y := by
  have := Fact.mk hp
  have h1 : (x - y) ^ (p ^ k) = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero k hp.ne_zero) |>.mp h1)

theorem aux [IsAlgClosed F] [CharP F p] (hp : p.Prime) {n r s : ℕ} (hn : 1 ≤ n) (hrs : r < s)
    (hs : s < n) (h : ∀ c : F, c ^ (p ^ n) = c → c ^ (p ^ r) = c ^ (p ^ s)) : False := by
  have hsub : FrobeniusFixedRootsCard.frobeniusPowFixedRoots₂ F p n ⊆ FrobeniusFixedRootsCard.frobeniusPowFixedRoots₂ F p (s - r) := by
    intro c hc
    rw [FrobeniusFixedRootsCard.mem_frobeniusPowFixedRoots_iff hp hn] at hc
    rw [FrobeniusFixedRootsCard.mem_frobeniusPowFixedRoots_iff hp (by omega)]
    have h1 := h c hc
    have h2 : c ^ (p ^ s) = (c ^ (p ^ (s - r))) ^ (p ^ r) := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hrs.le]
    rw [h2] at h1
    exact (frob_inj hp r h1).symm
  have hc1 := Finset.card_le_card hsub
  rw [FrobeniusFixedRootsCard.card_eq hp hn] at hc1
  have hc2 := FrobeniusFixedRootsCard.card_le (F := F) hp (n := s - r) (by omega)
  have h3 : p ^ (s - r) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

theorem modEq_of [IsAlgClosed F] [CharP F p] (hp : p.Prime) {n i j : ℕ} (hn : 1 ≤ n)
    (h : ∀ c : F, c ^ (p ^ n) = c → c ^ (p ^ i) = c ^ (p ^ j)) : i % n = j % n := by
  have h' : ∀ c : F, c ^ (p ^ n) = c → c ^ (p ^ (i % n)) = c ^ (p ^ (j % n)) := by
    intro c hc
    rw [← pow_mod hc, ← pow_mod hc]
    exact h c hc
  have hi : i % n < n := Nat.mod_lt _ (by omega)
  have hj : j % n < n := Nat.mod_lt _ (by omega)
  rcases lt_trichotomy (i % n) (j % n) with hlt | heq | hgt
  · exact (aux hp hn hlt hj h').elim
  · exact heq
  · exact (aux hp hn hgt hi fun c hc => (h' c hc).symm).elim

theorem of_modEq {n i j : ℕ} (h : i % n = j % n) (c : F) (hc : c ^ (p ^ n) = c) :
    c ^ (p ^ i) = c ^ (p ^ j) := by
  rw [pow_mod hc i, pow_mod hc j, h]

end FrobeniusPowersModEq
end G
end PadicSections

end
