import Gln.AutomorphicForms.GeneralLinear.DeterminantOperators.DerivativeLemmas

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ProductAlgebraTrace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators

theorem tr_pi (ι : Type) [Fintype ι] (x : ι → ℝ) : Algebra.trace ℝ (ι → ℝ) x = ∑ i, x i := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun ℝ ι)]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]

theorem trace_complex_pi (ι : Type) [Fintype ι] (x : ι → ℂ) : Algebra.trace ℂ (ι → ℂ) x = ∑ i, x i := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basisFun ℂ ι)]
  simp [Matrix.trace, Algebra.leftMulMatrix_eq_repr_mul]

theorem trace_real_pi_complex₂ (ι : Type) [Fintype ι] (x : ι → ℂ) : Algebra.trace ℝ (ι → ℂ) x = ∑ i, 2 * (x i).re := by
  rw [← Algebra.trace_trace (S := ℂ), trace_complex_pi, Algebra.trace_complex_apply, re_sum, Finset.mul_sum]

theorem trace_real_prod_pi (ι κ : Type) [Fintype ι] [Fintype κ] (x : (ι → ℝ) × (κ → ℂ)) :
    Algebra.trace ℝ ((ι → ℝ) × (κ → ℂ)) x = ∑ i, x.1 i + ∑ i, 2 * (x.2 i).re := by
  rw [Algebra.trace_prod_apply, tr_pi, trace_real_pi_complex₂]

theorem main : ArchimedeanTraceOfSection := by
  intro k _ _ σ c y
  have h := trace_real_prod_pi {w : InfinitePlace k // w.IsReal} {w : InfinitePlace k // w.IsComplex} (uS σ c * y)
  refine h.trans ?_
  unfold uS sS dgS
  by_cases hr : (InfinitePlace.mk σ).IsReal
  · simp only [dif_pos hr, if_pos hr]
    simp [Pi.single_apply, ite_mul]
  · simp only [dif_neg hr, if_neg hr]
    by_cases he : (InfinitePlace.mk σ).embedding = σ
    · simp only [if_pos he]
      simp [Pi.single_apply, ite_mul, apply_ite Complex.re, mul_ite]
    · simp only [if_neg he]
      simp [Pi.single_apply, ite_mul, apply_ite Complex.re, mul_ite]

end GeneralLinearForms.Proofs₂.ProductAlgebraTrace
