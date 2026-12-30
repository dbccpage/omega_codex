import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ActionOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace FamCut

open Polynomial

variable {K : Type} [Field K] {p : ℕ}

theorem exists_const_congr_of_pow_sub_self_lt_one [Fact p.Prime] [CharP (HE.Cl K) p] (u : ValuationSubring (HE.Cl K))
    {x : HE.Cl K} {n : ℕ} (hn : 1 ≤ n)
    (h : u.valuation (x ^ (p ^ n) - x) < 1) :
    ∃ c ∈ HE.kSet (K := K) p, u.valuation (x - c) < 1 := by
  set G : (HE.Cl K)[X] := X ^ (p ^ n) - X with hG
  have h2 : 2 ≤ p ^ n := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  have hmon : G.Monic := by
    rw [hG]; exact monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (by omega : 1 < p ^ n))
  have hG0 : G ≠ 0 := hmon.ne_zero
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := G) IsAlgClosed.card_roots_eq_natDegree
  rw [hmon.leadingCoeff, C_1, one_mul] at hfac
  have hev : G.eval x = (G.roots.map fun a => x - a).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun a _ => by simp
  have hGx : G.eval x = x ^ (p ^ n) - x := by rw [hG]; simp
  rw [← hGx, hev, map_multiset_prod, Multiset.map_map] at h
  by_contra hno
  push Not at hno
  apply (not_le.mpr h)
  refine Multiset.one_le_prod_of_one_le fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
  refine hno a ?_
  rw [mem_roots hG0, IsRoot.def, hG] at ha
  simp only [eval_sub, eval_pow, eval_X] at ha
  exact ⟨n, hn, sub_eq_zero.mp ha⟩

end FamCut
end G
end PadicSections
