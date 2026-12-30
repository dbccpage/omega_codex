import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.Agreement

noncomputable section

namespace PadicSections
namespace G
namespace ClosedStabiliserIntersection

open HE Polynomial

variable {K : Type} [Field K] (D : Datum K)

theorem mapJ_eval_X (j : D.Om → Cl K) (hj : j 1 = 1) (y : Cl K) : (mapCoefficients₂ D j X).eval y = y := by
  unfold mapCoefficients₂
  rw [support_X, Finset.sum_singleton, coeff_X_one, hj, eval_monomial, one_mul, pow_one]

theorem mapJ_eval_one (j : D.Om → Cl K) (hj : j 1 = 1) (y : Cl K) :
    (mapCoefficients₂ D j 1).eval y = 1 := by
  unfold mapCoefficients₂
  rw [← C_1, support_C one_ne_zero, Finset.sum_singleton, coeff_C_zero, hj, eval_monomial, one_mul,
    pow_zero]

theorem mapJ_fix {p : ℕ} (j : D.Om → Cl K) (P : Polynomial D.Om) (g : GK K) (y : Cl K)
    (hj : ∀ n, j (P.coeff n) ∈ kSet (K := K) p) (hg : ∀ x ∈ kSet (K := K) p, g x = x)
    (hy : g y = y) : g ((mapCoefficients₂ D j P).eval y) = (mapCoefficients₂ D j P).eval y := by
  unfold mapCoefficients₂
  rw [eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [eval_monomial, map_mul, map_pow, hg _ (hj n), hy]

theorem rootQ_kSet {p l : ℕ} [Fact p.Prime] [CharP D.Om p] (hl : l.Prime) (hpl : p ≠ l) (b : ℕ)
    (hb : 1 ≤ b) (hQ : 0 < Qb l D b - 1) (x : Cl K) (hx : x ^ (Qb l D b - 1) = 1) :
    x ∈ kSet (K := K) p := by
  have hfin := finite_rootsField_of_one_le p l D Fact.out hl hpl b hb
  obtain ⟨f, hf, -⟩ := card_rootsField_eq_ringChar_pow D.Om l b hfin
  rw [ringChar.eq D.Om p] at hf
  have hq : Qb l D b = p ^ f := hf
  refine ⟨f, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos f with h | h
    · rw [h, pow_zero] at hq; omega
    · exact h
  · rw [← hq]
    calc x ^ Qb l D b = x ^ (Qb l D b - 1 + 1) := by congr 1; omega
      _ = x := by rw [pow_succ, hx, one_mul]

theorem stab_closed (x : Cl K) : IsClosed (MulAction.stabilizer (GK K) x : Set (GK K)) := by
  haveI : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have hle : (IntermediateField.adjoin K {x}).fixingSubgroup ≤ MulAction.stabilizer (GK K) x := by
    intro g hg
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x
      (IntermediateField.mem_adjoin_simple_self K x)
  exact Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen _))

theorem iInf_closed (r : ℕ → Cl K) :
    IsClosed ((⨅ c, MulAction.stabilizer (GK K) (r c) : Subgroup (GK K)) : Set (GK K)) := by
  rw [Subgroup.coe_iInf]
  exact isClosed_iInter fun c ↦ stab_closed (r c)

theorem mem_iInf (r : ℕ → Cl K) (g : GK K) :
    g ∈ (⨅ c, MulAction.stabilizer (GK K) (r c) : Subgroup (GK K)) ↔ ∀ c, g (r c) = r c := by
  rw [Subgroup.mem_iInf]
  simp only [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]

end ClosedStabiliserIntersection
end G
end PadicSections
