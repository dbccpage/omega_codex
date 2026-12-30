import Gln.AnabelianGeometry.Foundations.Valuations.UnramifiedConstants.TeichmullerRoot

namespace PadicSections
namespace G

open Polynomial

variable {A : Type} [Field A]

theorem exists_teichmuller_lift_cofactor (W : ValuationSubring A) {p N : ℕ} [hp : Fact p.Prime] [CharP A p]
    [IsAlgClosed A] (hN : 1 ≤ N) {u : A} (hu : u ∈ W)
    (hlt : W.valuation (u ^ (p ^ N) - u) < 1) :
    ∃ d : A, d ^ (p ^ N) = d ∧ W.valuation (u - d) < 1 ∧ ∃ s : A, W.valuation s = 1 ∧
      s * (u - d) = u ^ (p ^ N) - u ∧ s ∈ Subring.closure (insert u {c | c ^ (p ^ N) = c}) := by
  classical
  set q := p ^ N with hqd
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq2 : 2 ≤ q := le_trans hp2 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ N := Nat.pow_le_pow_right (by omega) hN)
  set P : A[X] := X ^ q - X with hPd
  have hmon : P.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (by omega : 1 < q))
  have hP0 : P ≠ 0 := hmon.ne_zero
  have hspl : P.Splits := IsAlgClosed.splits P
  have hnd : P.roots.Nodup := nodup_roots (galois_poly_separable p q (dvd_pow_self p (by omega)))
  have hmem : ∀ c : A, c ∈ P.roots ↔ c ^ q = c := by
    intro c
    rw [mem_roots hP0, IsRoot, hPd]
    simp [sub_eq_zero]
  have heval : u ^ q - u = (P.roots.map (u - ·)).prod := by
    have := hspl.eval_eq_prod_roots u
    rw [hmon.leadingCoeff, one_mul] at this
    rw [← this, hPd]; simp
  have hWle : ∀ c ∈ P.roots, W.valuation (u - c) ≤ 1 := by
    intro c hc
    have hc1 : c ∈ W := by
      by_cases h0 : c = 0
      · rw [h0]; exact W.zero_mem
      rw [← ValuationSubring.valuation_le_one_iff,
        valuation_eq_one_of_pow_eq_self W hq2 ((hmem c).1 hc) h0]
    rw [ValuationSubring.valuation_le_one_iff]
    exact sub_mem hu hc1
  obtain ⟨d, hd, hdlt⟩ : ∃ d ∈ P.roots, W.valuation (u - d) < 1 := by
    by_contra hno
    push Not at hno
    have h1 : 1 ≤ W.valuation (u ^ q - u) := by
      rw [heval, map_multiset_prod, Multiset.map_map]
      refine Multiset.one_le_prod_of_one_le ?_
      intro x hx
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
      exact hno c hc
    exact absurd hlt (not_lt.2 h1)
  refine ⟨d, (hmem d).1 hd, hdlt, ((P.roots.erase d).map (u - ·)).prod, ?_, ?_, ?_⟩
  · rw [map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one ?_
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
    rw [hnd.mem_erase_iff] at hc
    have hdc : (d - c) ^ q = d - c := by
      rw [hqd, sub_pow_char_pow, ← hqd, (hmem d).1 hd, (hmem c).1 hc.2]
    have hv1 : W.valuation (d - c) = 1 :=
      valuation_eq_one_of_pow_eq_self W hq2 hdc (sub_ne_zero.2 (Ne.symm hc.1))
    show W.valuation (u - c) = 1
    have : u - c = (u - d) + (d - c) := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hv1]; exact hdlt), hv1]
  · rw [heval]
    conv_rhs => rw [← Multiset.cons_erase hd]
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm]
  · refine Subring.multiset_prod_mem _ _ ?_
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
    exact Subring.sub_mem _ (Subring.subset_closure (Set.mem_insert _ _))
      (Subring.subset_closure (Set.mem_insert_of_mem _ ((hmem c).1 (Multiset.mem_of_mem_erase hc))))

end G
end PadicSections
