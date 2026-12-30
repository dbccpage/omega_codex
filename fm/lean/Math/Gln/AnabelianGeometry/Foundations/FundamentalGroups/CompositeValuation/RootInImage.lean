import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Polynomial

theorem exists_map_eq_of_monic_eval_map_eq_zero {K1 K2 : Type} [Field K1] [IsAlgClosed K1] [Field K2] (φ : K1 →+* K2)
    (q : K1[X]) (hq : q.Monic) (y : K2) (hy : (q.map φ).eval y = 0) : ∃ r, φ r = y := by
  classical
  have hs := IsAlgClosed.splits q
  have he := hs.eq_prod_roots_of_monic hq
  rw [he, Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
    Multiset.map_map] at hy
  obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hy)
  refine ⟨c, ?_⟩
  simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    eval_sub, eval_X, eval_C] at hc0
  exact (sub_eq_zero.1 hc0).symm

end HR
end G
end PadicSections
