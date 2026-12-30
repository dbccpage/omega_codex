import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.LeastPoleOrders

noncomputable section

universe u

namespace PadicSections
namespace V

open B Classical

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (C : SinglePoleData L FL)

namespace SinglePoleData

theorem e_val_inj {a b : ℕ × Fin (C.m + 1)}
    (h : C.P.1.valuation (C.e a) = C.P.1.valuation (C.e b)) : a = b := by
  apply C.e_inj
  have := zpow_inj_of_ne_zero_of_lt_one₂ C.t0 C.t1 ((C.hasPoleOrderAwayRegular_monomial a).2.2.symm.trans (h.trans (C.hasPoleOrderAwayRegular_monomial b).2.2))
  omega

theorem indep : LinearIndependent L C.e :=
  linearIndependent_of_valuation_injective C.P.1.valuation (fun _ hc => C.cval hc) C.e
    (fun a => by rw [(C.hasPoleOrderAwayRegular_monomial a).2.2]; exact zpow_ne_zero _ C.t0) (fun _ _ h => C.e_val_inj h)

theorem prod_mem (i j : Fin (C.m + 1)) : C.om i * C.om j ∈ C.W :=
  C.A0_le (C.mul_mem (C.hasPoleOrderAwayRegular_om i).1 (C.hasPoleOrderAwayRegular_om j).1)

def pc (i j : Fin (C.m + 1)) : ℕ × Fin (C.m + 1) →₀ L :=
  Classical.choose (Finsupp.mem_span_range_iff_exists_finsupp.1 (C.prod_mem i j))

theorem structureConstants_sum_eq_mul (i j : Fin (C.m + 1)) :
    ((C.pc i j).sum fun q r => r • C.e q) = C.om i * C.om j :=
  Classical.choose_spec (Finsupp.mem_span_range_iff_exists_finsupp.1 (C.prod_mem i j))

def cc (i j k : Fin (C.m + 1)) : Polynomial L :=
  (C.pc i j).sum fun q r => if q.2 = k then Polynomial.monomial q.1 r else 0

theorem cc_coeff (i j k : Fin (C.m + 1)) (a : ℕ) : (C.cc i j k).coeff a = C.pc i j (a, k) := by
  unfold cc
  rw [Finsupp.sum, Polynomial.finsetSum_coeff]
  simp only [apply_ite (fun p : Polynomial L => p.coeff a), Polynomial.coeff_monomial,
    Polynomial.coeff_zero]
  rw [Finset.sum_eq_single (a, k)]
  · simp
  · intro q _ hq
    split_ifs with h1 h2
    · exact absurd (Prod.ext h2 h1) hq
    · rfl
    · rfl
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

theorem cc_rel (i j : Fin (C.m + 1)) :
    C.om i * C.om j = ∑ k, (C.cc i j k).eval₂ (algebraMap L FL) C.x * C.om k := by
  rw [← C.structureConstants_sum_eq_mul i j, Finsupp.sum]
  simp only [cc, Finsupp.sum, Polynomial.eval₂_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [apply_ite (fun p : Polynomial L => Polynomial.eval₂ (algebraMap L FL) C.x p),
    Polynomial.eval₂_monomial, Polynomial.eval₂_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [e, Algebra.smul_def]; ring

end SinglePoleData

end V
end PadicSections

namespace PadicSections
namespace V

open B Classical

variable {L FL : Type u} [Field L] [Field FL] [Algebra L FL] (C : SinglePoleData L FL)

namespace SinglePoleData

theorem top_term (i j : Fin (C.m + 1)) : ∃ q ∈ (C.pc i j).support,
    q.1 * (C.m + 1) + C.d q.2 = C.d i + C.d j ∧
      ∀ q' ∈ (C.pc i j).support, q'.1 * (C.m + 1) + C.d q'.2 ≤ C.d i + C.d j := by
  have hij := C.hasPoleOrderAwayRegular_mul (C.hasPoleOrderAwayRegular_om i) (C.hasPoleOrderAwayRegular_om j)
  have hsum := C.structureConstants_sum_eq_mul i j
  rw [Finsupp.sum] at hsum
  have hs : (C.pc i j).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum
    exact hij.2.1 hsum.symm
  have hv : ∀ q ∈ (C.pc i j).support, C.P.1.valuation (C.pc i j q • C.e q) =
      C.P.1.valuation (C.e q) := by
    intro q hq
    rw [Algebra.smul_def, map_mul, C.cval (Finsupp.mem_support_iff.1 hq), one_mul]
  obtain ⟨q, hq, hmax, hle⟩ := exists_valuation_sum_eq_max_of_injOn C.P.1.valuation (C.pc i j).support hs
    (fun q => C.pc i j q • C.e q)
    (fun a ha b hb h => C.e_val_inj (by rw [← hv a ha, ← hv b hb]; exact h))
  rw [hsum, hij.2.2, hv q hq, (C.hasPoleOrderAwayRegular_monomial q).2.2] at hmax
  refine ⟨q, hq, ?_, fun q' hq' => ?_⟩
  · have := zpow_inj_of_ne_zero_of_lt_one₂ C.t0 C.t1 hmax
    omega
  · have h1 := hle q' hq'
    rw [hv q' hq', hv q hq, (C.hasPoleOrderAwayRegular_monomial q').2.2, (C.hasPoleOrderAwayRegular_monomial q).2.2, ← hmax,
      zpow_le_zpow_iff_of_ne_zero_of_lt_one₂ C.t0 C.t1] at h1
    omega

theorem deg : MulTableDegreeCondition C.m C.d C.cc := by
  refine ⟨C.d_zero, fun i => (C.d_spec i).1, fun i j k hc => ?_, fun i j => ?_⟩
  · obtain ⟨-, -, -, hle⟩ := C.top_term i j
    have hne : C.pc i j ((C.cc i j k).natDegree, k) ≠ 0 := by
      rw [← C.cc_coeff]; exact Polynomial.leadingCoeff_ne_zero.2 hc
    have := hle _ (Finsupp.mem_support_iff.2 hne)
    simp only at this
    linarith
  · obtain ⟨q, hq, heq, hle⟩ := C.top_term i j
    have hk : q.2 = i + j := by
      apply Fin.ext
      rw [Fin.val_add, ← (C.d_spec q.2).1, ← (C.d_spec i).1, ← (C.d_spec j).1, ← Nat.add_mod,
        ← heq, Nat.mul_comm, Nat.mul_add_mod]
    have hq0 : C.pc i j q ≠ 0 := Finsupp.mem_support_iff.1 hq
    have hnd : (C.cc i j (i + j)).natDegree = q.1 := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [C.cc_coeff]
        by_contra hne
        have := hle _ (Finsupp.mem_support_iff.2 hne)
        simp only at this
        rw [← hk] at this
        have h2 : N * (C.m + 1) ≤ q.1 * (C.m + 1) := by omega
        have := Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos _)
        omega
      · rw [C.cc_coeff, ← hk]; exact hq0
    refine ⟨?_, ?_⟩
    · rw [Polynomial.leadingCoeff, hnd, C.cc_coeff, ← hk]
      exact isUnit_iff_ne_zero.2 hq0
    · rw [hnd, ← hk, ← heq, Nat.mul_comm]

end SinglePoleData

end V
end PadicSections
