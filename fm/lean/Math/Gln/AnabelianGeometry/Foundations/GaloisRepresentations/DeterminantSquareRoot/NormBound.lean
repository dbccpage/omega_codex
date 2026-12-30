import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.NormOfPrime

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_le_one_of_eval_map_monic_eq_zero {l : ℕ} [Fact l.Prime] (f : Polynomial ℤ_[l]) (hf : f.Monic) (y : EllAdicAlgClosure l)
    (h : (f.map ((algebraMap ℚ_[l] (EllAdicAlgClosure l)).comp PadicInt.Coe.ringHom)).eval y = 0) : ‖y‖ ≤ 1 := by
  by_contra hy
  push Not at hy
  set φ := (algebraMap ℚ_[l] (EllAdicAlgClosure l)).comp PadicInt.Coe.ringHom with hφ
  set g := f.map φ with hg
  have hgm : g.Monic := hf.map φ
  set n := g.natDegree with hn
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hgm.coeff_natDegree, one_mul] at h
  have hc : ∀ i, ‖g.coeff i‖ ≤ 1 := by
    intro i
    rw [hg, Polynomial.coeff_map, hφ, RingHom.comp_apply]
    have := PadicAlgCl.norm_extends l (PadicInt.Coe.ringHom (f.coeff i))
    exact le_of_eq_of_le this (PadicInt.norm_le_one _)
  have hlt : ‖∑ i ∈ Finset.range n, g.coeff i * y ^ i‖ < ‖y‖ ^ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
        (Finset.nonempty_range_iff.2 hpos.ne') (fun i => g.coeff i * y ^ i)
      refine lt_of_le_of_lt hle ?_
      rw [norm_mul, norm_pow]
      have hi' : i < n := Finset.mem_range.1 hi
      calc ‖g.coeff i‖ * ‖y‖ ^ i ≤ 1 * ‖y‖ ^ i := by
            gcongr
            exact hc i
        _ = ‖y‖ ^ i := one_mul _
        _ < ‖y‖ ^ n := pow_lt_pow_right₀ hy hi'
  have he : ∑ i ∈ Finset.range n, g.coeff i * y ^ i = -(y ^ n) := eq_neg_of_add_eq_zero_left h
  rw [he, norm_neg, norm_pow] at hlt
  exact lt_irrefl _ hlt

theorem norm_le_pow_of_mem_prime_pow_integral {l : ℕ} [Fact l.Prime] (k : ℕ) {E : Type} [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (x : E) (hx : InPowMulIntegralClosure l k x) : ‖j x‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ k := by
  obtain ⟨f, hf, he⟩ := hx
  have hy : (f.map ((algebraMap ℚ_[l] (EllAdicAlgClosure l)).comp PadicInt.Coe.ringHom)).eval
      (j (x / (l : E) ^ k)) = 0 := by
    have := congrArg (j : E →+* EllAdicAlgClosure l) he
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at this
    rw [Polynomial.eval_map]
    convert this using 2
    all_goals try rfl
    rw [← RingHom.comp_assoc]
    congr 1
    ext c
    simp
  have h1 := norm_le_one_of_eval_map_monic_eq_zero f hf _ hy
  have hl0 : (l : E) ≠ 0 := by
    have : (l : E) = algebraMap ℚ_[l] E (l : ℚ_[l]) := by simp
    rw [this]
    exact (map_ne_zero _).2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hx' : x = (x / (l : E) ^ k) * (l : E) ^ k := by field_simp
  rw [hx', map_mul, norm_mul, map_pow, map_natCast, norm_pow]
  have := norm_nonneg ((l : EllAdicAlgClosure l))
  calc ‖j (x / (l : E) ^ k)‖ * ‖(l : EllAdicAlgClosure l)‖ ^ k ≤ 1 * ‖(l : EllAdicAlgClosure l)‖ ^ k := by gcongr
    _ = _ := one_mul _
end FunctionFieldLFunctionRoots
end G
end PadicSections
