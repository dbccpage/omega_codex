import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteFields.ClosureAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusFixedRoots₃

open Polynomial Classical

variable {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]

def frobeniusFixedRoots (n : ℕ) : Finset k := ((X ^ p ^ n - X : k[X]).roots.toFinset)

theorem ne_zero_poly {n : ℕ} (hn : 1 ≤ n) : (X ^ p ^ n - X : k[X]) ≠ 0 :=
  FiniteField.X_pow_card_sub_X_ne_zero k (Nat.one_lt_pow (by omega) hp.out.one_lt)

theorem mem_frobeniusFixedRoots {n : ℕ} (hn : 1 ≤ n) (x : k) : x ∈ frobeniusFixedRoots (k := k) p n ↔ x ^ p ^ n = x := by
  unfold frobeniusFixedRoots
  rw [Multiset.mem_toFinset, mem_roots (ne_zero_poly p hn), IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]

theorem card_frobeniusFixedRoots [IsAlgClosed k] {n : ℕ} (hn : 1 ≤ n) : (frobeniusFixedRoots (k := k) p n).card = p ^ n := by
  unfold frobeniusFixedRoots
  have hs : (X ^ p ^ n - X : k[X]).Separable := galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hs), splits_iff_card_roots.1 (IsAlgClosed.splits _)]
  exact FiniteField.X_pow_card_sub_X_natDegree_eq k (Nat.one_lt_pow (by omega) hp.out.one_lt)

theorem fix_gcd {x : k} (a b : ℕ) (ha : x ^ p ^ a = x) (hb : x ^ p ^ b = x) : x ^ p ^ (Nat.gcd a b) = x := by
  revert ha hb
  refine Nat.gcd.induction (P := fun a b => x ^ p ^ a = x → x ^ p ^ b = x → x ^ p ^ (Nat.gcd a b) = x) a b ?_ ?_
  · intro n _ hn; simpa using hn
  · intro m n _ ih hm hn
    rw [Nat.gcd_rec]
    apply ih _ hm
    rw [← RtL_SepOf_Aut.pow_mod p hm n]; exact hn

theorem dvd_of_sub [IsAlgClosed k] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ∀ x : k, x ^ p ^ a = x → x ^ p ^ b = x) : a ∣ b := by
  have hg : 1 ≤ Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (by omega)
  have hsub : frobeniusFixedRoots (k := k) p a ⊆ frobeniusFixedRoots p (Nat.gcd a b) := by
    intro x hx
    rw [mem_frobeniusFixedRoots p ha] at hx
    rw [mem_frobeniusFixedRoots p hg]
    exact fix_gcd p a b hx (h x hx)
  have hc := Finset.card_le_card hsub
  rw [card_frobeniusFixedRoots p ha, card_frobeniusFixedRoots p hg] at hc
  have hle : a ≤ Nat.gcd a b := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hc
  have hge : Nat.gcd a b ≤ a := Nat.gcd_le_left _ (by omega)
  have heq : Nat.gcd a b = a := le_antisymm hge hle
  rw [← heq]; exact Nat.gcd_dvd_right a b

theorem cover (h : PadicSections.V.IsAlgebraicOverFiniteField k) (F : Finset k) : ∃ N, 1 ≤ N ∧ ∀ x ∈ F, x ^ p ^ N = x := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, le_refl _, by simp⟩
  | insert a F _ ih =>
    obtain ⟨N, hN, hF⟩ := ih
    obtain ⟨n, hn, ha⟩ := LayerFrobenius.exists_pow_prime_pow_eq_self₂ p h a
    refine ⟨N * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [mul_comm]; exact RtL_SepOf_Aut.pow_mul_id p ha N
    · exact RtL_SepOf_Aut.pow_mul_id p (hF x hx) n

def fsub (n : ℕ) : Subfield k := (iterateFrobenius k p n).eqLocusField (RingHom.id k)

theorem mem_fsub_iff (n : ℕ) (x : k) : x ∈ fsub (k := k) p n ↔ x ^ p ^ n = x := by
  unfold fsub; rw [RingHom.mem_eqLocusField, iterateFrobenius_def]; rfl

theorem neg_pow' (n : ℕ) (x : k) : (-x) ^ p ^ n = -(x ^ p ^ n) := by
  have := map_neg (iterateFrobenius k p n) x
  simpa [iterateFrobenius_def] using this

end FrobeniusFixedRoots₃
end G
end PadicSections
