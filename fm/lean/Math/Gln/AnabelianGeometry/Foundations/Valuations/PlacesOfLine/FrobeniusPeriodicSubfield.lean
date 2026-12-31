import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPeriodicSubfield

variable {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [CharP F p] in
theorem iter {x : F} {a : ℕ} (h : x ^ (p ^ a) = x) (b : ℕ) : x ^ (p ^ (a * b)) = x := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem one_le_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

def sub : Subfield F where
  carrier := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}
  zero_mem' := ⟨1, le_rfl, by simp [(Fact.out : p.Prime).pos.ne']⟩
  one_mem' := ⟨1, le_rfl, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, one_le_mul ha hb, ?_⟩
    rw [add_pow_char_pow, iter p hx b, show a * b = b * a from mul_comm a b, iter p hy a]
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, one_le_mul ha hb, ?_⟩
    rw [mul_pow, iter p hx b, show a * b = b * a from mul_comm a b, iter p hy a]
  neg_mem' := by
    rintro x ⟨a, ha, hx⟩
    refine ⟨a, ha, ?_⟩
    have := sub_pow_char_pow (R := F) (p := p) 0 x (n := a)
    rw [zero_sub] at this
    rw [this, hx, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_sub]
  inv_mem' := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [inv_pow, hx]⟩

theorem mem_sub {x : F} : x ∈ sub (F := F) p ↔ ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := Iff.rfl

end FrobeniusPeriodicSubfield
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusPeriodicSubfield

variable {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] [CharP F p] in
theorem pow_dvd {x : F} {a N : ℕ} (h : x ^ (p ^ a) = x) (hd : a ∣ N) : x ^ (p ^ N) = x := by
  obtain ⟨b, rfl⟩ := hd
  exact iter p h b

theorem mem_of_root {P : Polynomial F} (hP : P ≠ 0) (hc : ∀ n, P.coeff n ∈ sub (F := F) p)
    {x : F} (hx : P.eval x = 0) : x ∈ sub (F := F) p := by
  classical
  choose nf hnf1 hnf using fun n => hc n
  set N := ∏ i ∈ P.support, nf i with hN
  have hN1 : 1 ≤ N := by
    rw [hN]
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => by
      have := hnf1 i; omega)
  have hfix : ∀ n, (P.coeff n) ^ (p ^ N) = P.coeff n := by
    intro n
    by_cases hn : n ∈ P.support
    · exact pow_dvd p (hnf n) (Finset.dvd_prod_of_mem _ hn)
    · rw [Polynomial.notMem_support_iff.mp hn]
      simp [(Fact.out : p.Prime).ne_zero]
  set fr : F →+* F := iterateFrobenius F p N with hfr
  have hfrx : ∀ y, fr y = y ^ (p ^ N) := fun y => by rw [hfr, iterateFrobenius_def]
  have hmap : P.map fr = P := by
    ext n
    rw [Polynomial.coeff_map, hfrx, hfix]
  have hroot : ∀ k : ℕ, P.eval (fr^[k] x) = 0 := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, ih, map_zero]
  have hfin : {y | P.eval y = 0}.Finite := by
    have := (P.roots.toFinset).finite_toSet
    refine this.subset fun y hy => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    exact hy
  have hni : ¬ Function.Injective (fun k : ℕ => fr^[k] x) := by
    intro hinj
    exact Set.infinite_of_injective_forall_mem hinj (fun k => show P.eval (fr^[k] x) = 0 from
      hroot k) |>.elim hfin
  have hit : ∀ m : ℕ, fr^[m] x = x ^ (p ^ (N * m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hfrx, ← pow_mul, ← pow_add, Nat.mul_succ, add_comm]
  have hinjf : ∀ m, Function.Injective (fr^[m]) := fun m => fr.injective.iterate m
  rw [Function.Injective] at hni
  push Not at hni
  obtain ⟨j, k, hjk, hne⟩ := hni
  have key : ∀ j k : ℕ, j < k → fr^[j] x = fr^[k] x → x ∈ sub (F := F) p := by
    intro j k hlt he
    have : fr^[k] x = fr^[j] (fr^[k - j] x) := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
    rw [this] at he
    have h2 := (hinjf j he).symm
    rw [hit] at h2
    exact ⟨N * (k - j), one_le_mul hN1 (by omega), h2⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact key j k h hjk
  · exact key k j h hjk.symm

end FrobeniusPeriodicSubfield
end G
end PadicSections
