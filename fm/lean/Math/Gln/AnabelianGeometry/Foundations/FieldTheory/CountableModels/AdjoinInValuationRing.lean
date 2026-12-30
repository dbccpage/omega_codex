import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace AdjoinMembership

open Polynomial

theorem aeval_mem {F k1 : Type} [Field F] [Field k1] [Algebra k1 F] (V : ValuationSubring F)
    (hk : ∀ c : k1, algebraMap k1 F c ∈ V) {x : F} (hx : x ∈ V) (r : k1[X]) : aeval x r ∈ V := by
  rw [aeval_eq_sum_range]
  refine Subring.sum_mem V.toSubring fun i _ => ?_
  rw [Algebra.smul_def]
  exact V.mul_mem _ _ (hk _) (V.pow_mem hx i)

theorem inv_aeval_mem {F k1 : Type} [Field F] [Field k1] [IsAlgClosed k1] [Algebra k1 F]
    (V : ValuationSubring F) (hk : ∀ c : k1, algebraMap k1 F c ∈ V) {x : F}
    (hne : ∀ c : k1, (x - algebraMap k1 F c)⁻¹ ∈ V) (s : k1[X]) : (aeval x s)⁻¹ ∈ V := by
  rw [(IsAlgClosed.splits s).eq_prod_roots, map_mul, aeval_C, map_multiset_prod,
    Multiset.map_map, mul_inv]
  refine V.mul_mem _ _ ?_ ?_
  · rw [← map_inv₀]; exact hk _
  · induction s.roots using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, mul_inv]
      refine V.mul_mem _ _ ?_ ih
      simpa using hne a

theorem adjoin_le {F k1 : Type} [Field F] [Field k1] [IsAlgClosed k1] [Algebra k1 F]
    (V : ValuationSubring F) (hk : ∀ c : k1, algebraMap k1 F c ∈ V) {x : F} (hx : x ∈ V)
    (hne : ∀ c : k1, (x - algebraMap k1 F c)⁻¹ ∈ V) :
    ∀ y ∈ IntermediateField.adjoin k1 ({x} : Set F), y ∈ V := by
  intro y hy
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k1 y).1 hy
  rw [div_eq_mul_inv]
  exact V.mul_mem _ _ (aeval_mem V hk hx r) (inv_aeval_mem V hk hne s)

end AdjoinMembership
end G
end PadicSections
