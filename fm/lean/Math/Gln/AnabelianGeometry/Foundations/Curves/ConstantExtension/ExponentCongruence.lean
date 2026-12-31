import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs04

noncomputable section

namespace PadicSections
namespace G
namespace ExtensionExponentPowers

open KummerReductionSourceData

theorem exists_pow_eq_pow_mul_pow_of_zmod_eq {L : Type} [Field L] {a : L} (ha : a ≠ 0) {N e e' : ℕ}
    (h : (e : ZMod N) = (e' : ZMod N)) : ∃ u : L, u ≠ 0 ∧ a ^ e = a ^ e' * u ^ N := by
  have hm := (ZMod.natCast_eq_natCast_iff' e e' N).1 h
  have h1 : a ^ e = a ^ (e % N) * (a ^ (e / N)) ^ N := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div']
  have h2 : a ^ e' = a ^ (e' % N) * (a ^ (e' / N)) ^ N := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div']
  have hX : a ^ (e' / N) ≠ 0 := pow_ne_zero _ ha
  refine ⟨a ^ (e / N) / a ^ (e' / N), div_ne_zero (pow_ne_zero _ ha) hX, ?_⟩
  rw [h1, h2, hm, div_pow]
  field_simp

theorem exists_prod_pow_eq_mul_pow_of_zmod_eq {L ι : Type} [Field L] [Fintype ι] (a : ι → L) (ha : ∀ i, a i ≠ 0)
    {N : ℕ} (e e' : ι → ℕ) (h : ∀ i, (e i : ZMod N) = (e' i : ZMod N)) :
    ∃ u : L, u ≠ 0 ∧ ∏ i, a i ^ e i = (∏ i, a i ^ e' i) * u ^ N := by
  classical
  choose u hu0 hu using fun i => exists_pow_eq_pow_mul_pow_of_zmod_eq (ha i) (h i)
  refine ⟨∏ i, u i, Finset.prod_ne_zero_iff.2 (fun i _ => hu0 i), ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hu i

theorem pow_sub_one_ne_zero_of_two_le {q : ℕ} (hq : 2 ≤ q) {k : ℕ} (hk : 1 ≤ k) : q ^ k - 1 ≠ 0 := by
  have : q ≤ q ^ k := Nat.le_self_pow (by omega) q
  omega

theorem zmod_val_cast_of_eq {a b : ℕ} (h : a = b) (x : ZMod b) : (ZMod.cast x : ZMod a).val = x.val := by
  subst h; simp [ZMod.cast_id]

theorem cast_cast_eq_cast_of_dvd {q f t : ℕ} (hq : 2 ≤ q) (hf : 1 ≤ f)
    (s : Fin t → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1))
    (hs : ∀ i w m n, 1 ≤ n → m ∣ n → ZMod.cast (s i w n) = s i w m) (Q : ℕ) (hQ : Q = q ^ f) :
    ∀ i w m n, 1 ≤ n → m ∣ n →
      (ZMod.cast ((ZMod.cast (s i w (f * n)) : ZMod (Q ^ n - 1))) : ZMod (Q ^ m - 1)) =
        ZMod.cast (s i w (f * m)) := by
  intro i w m n hn hmn
  have hm : 1 ≤ m := Nat.pos_of_dvd_of_pos hmn hn
  have hQ2 : 2 ≤ Q := by subst hQ; exact le_trans hq (Nat.le_self_pow (by omega) q)
  have hA : Q ^ n - 1 = q ^ (f * n) - 1 := by rw [hQ, ← pow_mul]
  have hB : Q ^ m - 1 = q ^ (f * m) - 1 := by rw [hQ, ← pow_mul]
  haveI : NeZero (Q ^ n - 1) := ⟨pow_sub_one_ne_zero_of_two_le hQ2 hn⟩
  haveI : NeZero (Q ^ m - 1) := ⟨pow_sub_one_ne_zero_of_two_le hQ2 hm⟩
  haveI : NeZero (q ^ (f * n) - 1) := ⟨pow_sub_one_ne_zero_of_two_le hq (by nlinarith)⟩
  haveI : NeZero (q ^ (f * m) - 1) := ⟨pow_sub_one_ne_zero_of_two_le hq (by nlinarith)⟩
  have hc := hs i w (f * m) (f * n) (by nlinarith) (Nat.mul_dvd_mul_left f hmn)
  rw [← hc]
  simp only [ZMod.cast_eq_val, ZMod.val_natCast]
  rw [ZMod.natCast_eq_natCast_iff' _ _ (Q ^ m - 1), hA, hB,
    Nat.mod_eq_of_lt (ZMod.val_lt (s i w (f * n))), Nat.mod_mod]

theorem exponentsIndependent_cast_of_eq_pow {q f t : ℕ} (s : Fin t → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1)) (Q : ℕ)
    (hQ : Q = q ^ f)
    (h : ExponentsIndependent (q ^ f) (fun i w n => (ZMod.cast (s i w (f * n)) : ZMod ((q ^ f) ^ n - 1)))) :
    ExponentsIndependent Q (fun i w n => (ZMod.cast (s i w (f * n)) : ZMod (Q ^ n - 1))) := by
  subst hQ; exact h

theorem natCast_pow_mul_pow_eq_zmod {q f n a b c Q : ℕ} (hQ : Q = q ^ f)
    (H : (q : ZMod ((q ^ f) ^ n - 1)) ^ a =
      ((q ^ f : ℕ) : ZMod ((q ^ f) ^ n - 1)) ^ b * (q : ZMod ((q ^ f) ^ n - 1)) ^ c) :
    ((q ^ c * Q ^ b : ℕ) : ZMod (Q ^ n - 1)) = ((q ^ a : ℕ) : ZMod (Q ^ n - 1)) := by
  subst hQ
  push_cast at H ⊢
  rw [H]; ring

end ExtensionExponentPowers
end G
end PadicSections
