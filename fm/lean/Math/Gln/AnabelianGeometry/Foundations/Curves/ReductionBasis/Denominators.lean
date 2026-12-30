import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionBasis.WeightedLifts
import Gln.AnabelianGeometry.Foundations.Curves.ReductionBasis.Pivoting
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem LtL_den1 {x : F} (hx : x ∈ Ω⟮M.t⟯) : ∃ Q : Polynomial b.O, Q.map b.r ≠ 0 ∧
    ∃ A : Polynomial Ω, x * aeval M.t (Q.map b.O.subtype) = aeval M.t A := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff Ω _).1 hx
  by_cases hq : q = 0
  · exact ⟨1, by simp, 0, by simp [hq]⟩
  obtain ⟨d, hd, q', hq', rfl⟩ := exists_eq_C_mul_map_reduction_ne_zero₂ b q hq
  have hq'0 : q'.map b.O.subtype ≠ 0 := by intro h; apply hq; rw [h, mul_zero]
  have hne : aeval M.t (q'.map b.O.subtype) ≠ 0 := fun h => M.ff.2.1 ⟨_, hq'0, h⟩
  refine ⟨q', hq', C d⁻¹ * p, ?_⟩
  rw [map_mul, map_mul, aeval_C, aeval_C, map_inv₀]
  have hdF : algebraMap Ω F d ≠ 0 := (_root_.map_ne_zero _).2 hd
  field_simp

theorem LtL_den {ι : Type} [Fintype ι] (g : ι → F) (hg : ∀ k, g k ∈ Ω⟮M.t⟯) :
    ∃ Q : Polynomial b.O, Q.map b.r ≠ 0 ∧ ∀ k, ∃ A : Polynomial Ω,
      g k * aeval M.t (Q.map b.O.subtype) = aeval M.t A := by
  choose Q hQ A hA using fun k => LtL_den1 M (hg k)
  refine ⟨∏ k, Q k, ?_, fun k => ?_⟩
  · rw [Polynomial.map_prod]; exact Finset.prod_ne_zero_iff.2 (fun k _ => hQ k)
  · refine ⟨A k * ∏ k' ∈ Finset.univ.erase k, (Q k').map b.O.subtype, ?_⟩
    rw [Polynomial.map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), map_mul,
      ← mul_assoc, hA k, map_mul]

theorem red_combination_of_unit_denominator (i : Fin M.n) {ι : Type} [Fintype ι] (w : ι → F) (hw : ∀ p, w p ∈ M.V i)
    (U : ι → Polynomial b.O) (Q : Polynomial b.O) (hQ : Q.map b.r ≠ 0) (x : F)
    (hx : aeval M.t (Q.map b.O.subtype) * x = ∑ p, aeval M.t ((U p).map b.O.subtype) * w p) :
    x ∈ M.V i ∧ M.red i x * aeval (M.red i M.t) (Q.map b.r) =
      ∑ p, aeval (M.red i M.t) ((U p).map b.r) * M.red i (w p) := by
  set Y : M.V i := ∑ p, PolynomialEvalValuationRing M i (U p) * ⟨w p, hw p⟩ with hY
  have hYc : (Y : F) = ∑ p, aeval M.t ((U p).map b.O.subtype) * w p := by
    rw [hY]; push_cast; simp only [polynomialEvalValuationRing_coe]
  have hQv := polynomialEvalValuationRing_unit M i hQ
  rw [polynomialEvalValuationRing_coe] at hQv
  have hxv : x ∈ M.V i := by
    rw [← ValuationSubring.valuation_le_one_iff]
    have h1 := congrArg (M.V i).valuation hx
    rw [map_mul, hQv, one_mul, ← hYc] at h1
    rw [h1]; exact (ValuationSubring.valuation_le_one _ _)
  refine ⟨hxv, ?_⟩
  have hQm : aeval M.t (Q.map b.O.subtype) ∈ M.V i := by
    rw [← polynomialEvalValuationRing_coe]; exact (PolynomialEvalValuationRing M i Q).2
  have e1 := LtL_red_mul M hQm hxv
  rw [hx, ← hYc, reduction_eq_residueMap M i Y.2, reduction_eq_residueMap M i hQm] at e1
  have e2 : (⟨aeval M.t (Q.map b.O.subtype), hQm⟩ : M.V i) = PolynomialEvalValuationRing M i Q :=
    Subtype.ext (polynomialEvalValuationRing_coe M i Q).symm
  rw [e2, residueMap_polynomialEvalValuationRing] at e1
  rw [mul_comm, ← e1]
  have e3 : (⟨(Y : F), Y.2⟩ : M.V i) = Y := rfl
  rw [e3, hY, map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [map_mul, residueMap_polynomialEvalValuationRing, reduction_eq_residueMap M i (hw p)]
end
end PadicSections.G.LocalCurveModels
