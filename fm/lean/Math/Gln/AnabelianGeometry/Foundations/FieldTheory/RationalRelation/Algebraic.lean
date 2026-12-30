import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalRelation.Statements

noncomputable section

namespace PadicSections
namespace G

theorem exists_uniform_frobenius_pow_fixing_coeff {E : Type} [Field E] {p : ℕ} (hp : p ≠ 0) (P : Polynomial E)
    (hc : ∀ n, ∃ k, 1 ≤ k ∧ P.coeff n ^ (p ^ k) = P.coeff n) :
    ∃ N, 1 ≤ N ∧ ∀ n, P.coeff n ^ (p ^ N) = P.coeff n := by
  classical
  choose k hk1 hk using hc
  refine ⟨∏ n ∈ P.support, k n, ?_, fun n => ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun n _ => by have := hk1 n; omega)
  · by_cases hn : n ∈ P.support
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem k hn
      rw [hc]
      exact pow_pow_mul_eq_self_of_pow_pow_eq_self₆ (hk n) c
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact zero_pow (pow_ne_zero _ hp)

theorem root_fixed_by_frobenius_power : RootFixedByFrobeniusPower := by
  intro p _ E _ _ P t hP hc ht
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨N, hN1, hN⟩ := exists_uniform_frobenius_pow_fixing_coeff hp P hc
  set F := iterateFrobenius E p N with hFdef
  have hFx : ∀ x, F x = x ^ (p ^ N) := fun x => iterateFrobenius_def p N x
  have hmap : P.map F = P := by
    ext n
    rw [Polynomial.coeff_map, hFx, hN n]
  have hroot : ∀ s, P.eval s = 0 → P.eval (F s) = 0 := by
    intro s hs
    have e : F (P.eval s) = (P.map F).eval (F s) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    rw [hmap] at e
    rw [← e, hs, map_zero]
  have hj : ∀ j : ℕ, P.eval (t ^ (p ^ (N * j))) = 0 := by
    intro j
    induction j with
    | zero => simpa using ht
    | succ j ih =>
      have := hroot _ ih
      rw [hFx, ← pow_mul, ← pow_add] at this
      rwa [Nat.mul_succ]
  let f : ℕ → P.roots.toFinset := fun j =>
    ⟨t ^ (p ^ (N * j)), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hj j))⟩
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have key : ∀ a b, a < b → t ^ (p ^ (N * a)) = t ^ (p ^ (N * b)) →
      ∃ k, 1 ≤ k ∧ t ^ (p ^ k) = t := by
    intro a b hlt he
    refine ⟨N * (b - a), Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    have hinj := (iterateFrobenius E p (N * a)).injective
    apply hinj
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add]
    have : N * (b - a) + N * a = N * b := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [this, he]
  have he : t ^ (p ^ (N * a)) = t ^ (p ^ (N * b)) := congrArg Subtype.val hfab
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact key a b h he
  · exact key b a h he.symm

end G
end PadicSections
