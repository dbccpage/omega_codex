import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.CommonExponent
import Gln.AnabelianGeometry.Foundations.LFunctions.RootNumber.ProductOfRoots

noncomputable section

open scoped Classical
open Filter Topology Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime]

theorem add_one_pow_sub_one_sub_pow_eq_sum_choose (y : PadicAlgCl l) (r : ℕ) : (y + 1) ^ (r + 2) - 1 - y ^ (r + 2) =
    ∑ k ∈ Finset.range (r + 1), y ^ (k + 1) * ((r + 2).choose (k + 1) : PadicAlgCl l) := by
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.choose_zero_right,
    Nat.sub_self]
  ring

theorem norm_sub_one_lt_of_norm_pow_prime_sub_one_lt {x : PadicAlgCl l} (hx : ‖x ^ l - 1‖ < 1) : ‖x - 1‖ < 1 := by
  have hq := (Fact.out : l.Prime)
  have h1 : ‖x‖ ^ l = 1 := by rw [← norm_pow]; exact padicAlgCl_norm_eq_one_of_norm_sub_one_lt₂ l hx
  have h2 : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq.ne_zero).1 h1
  have hy1 : ‖x - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) ?_
    rw [h2, norm_neg, norm_one, max_self]
  by_contra hc
  have hy : ‖x - 1‖ = 1 := le_antisymm hy1 (not_lt.1 hc)
  obtain ⟨r, hr⟩ : ∃ r, l = r + 2 := ⟨l - 2, by have := hq.two_le; omega⟩
  have hexp := add_one_pow_sub_one_sub_pow_eq_sum_choose (x - 1) r
  rw [sub_add_cancel, ← hr] at hexp
  have hS : ‖∑ k ∈ Finset.range (r + 1), (x - 1) ^ (k + 1) * (l.choose (k + 1) : PadicAlgCl l)‖
      ≤ ‖(l : PadicAlgCl l)‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) ?_
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨t, ht⟩ := hq.dvd_choose_self (k := k + 1) (by omega) (by omega)
    rw [ht, Nat.cast_mul, norm_mul, norm_mul, norm_pow, hy, one_pow, one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ t)
  have e2 : (x - 1) ^ l = (x ^ l - 1) + -(x ^ l - 1 - (x - 1) ^ l) := by ring
  have h3 : ‖(x - 1) ^ l‖ < 1 := by
    rw [e2]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx ?_)
    rw [norm_neg, hexp]
    exact lt_of_le_of_lt hS (PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l)
  rw [norm_pow, hy, one_pow] at h3
  exact lt_irrefl _ h3

theorem norm_sub_one_lt_of_norm_pow_prime_pow_sub_one_lt {x : PadicAlgCl l} (m : ℕ) (hx : ‖x ^ (l ^ m) - 1‖ < 1) :
    ‖x - 1‖ < 1 := by
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ, pow_mul] at hx
    exact ih (norm_sub_one_lt_of_norm_pow_prime_sub_one_lt hx)

theorem exists_rootOfUnity_norm_sub_lt_one (w : PadicAlgCl l) (r : ℕ) (hr : 0 < r) (h : ‖w ^ r - 1‖ < 1) :
    ∃ ζ : PadicAlgCl l, ζ ^ r = 1 ∧ ‖w - ζ‖ < 1 := by
  set P : (PadicAlgCl l)[X] := X ^ r - C 1 with hP
  have hmon : P.Monic := monic_X_pow_sub_C 1 hr.ne'
  have hspl : P.roots.card = P.natDegree :=
    splits_iff_card_roots.1 (IsAlgClosed.splits P)
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hspl
  have hev : (P.roots.map fun a => w - a).prod = w ^ r - 1 := by
    have := congrArg (Polynomial.eval w) hprod
    rw [Polynomial.eval_multiset_prod, Multiset.map_map] at this
    simpa [hP, Function.comp_def] using this
  by_contra hc
  push Not at hc
  have hall : ∀ a ∈ P.roots, 1 ≤ ‖w - a‖ := by
    intro a ha
    have hroot : a ^ r = 1 := by
      have := (mem_roots hmon.ne_zero).1 ha
      simpa [hP, sub_eq_zero] using this
    exact hc a hroot
  have key : ∀ S : Multiset (PadicAlgCl l), (∀ a ∈ S, 1 ≤ ‖w - a‖) →
      1 ≤ ‖(S.map fun a => w - a).prod‖ := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intro _; simp
    | cons b S ih =>
      intro hS
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_le_mul_of_one_le_of_one_le (hS b (Multiset.mem_cons_self b S))
        (ih fun a ha => hS a (Multiset.mem_cons_of_mem ha))
  have := key _ hall
  rw [hev] at this
  exact absurd h (not_lt.2 this)

end FunctionFieldLFunctionRoots
end G
end PadicSections
