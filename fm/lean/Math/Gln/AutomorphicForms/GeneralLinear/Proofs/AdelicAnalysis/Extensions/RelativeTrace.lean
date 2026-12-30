import Gln.AutomorphicForms.GeneralLinear.AdelicAnalysis.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticExtensionData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem quad (k k' : Type) [Field k] [CharZero k] [Field k'] [Algebra k k'] (h : Module.finrank k k' = 2) :
    ∃ θ c : k', Algebra.trace k k' c = 0 ∧ Algebra.trace k k' (c * θ) = 1 ∧
      ∀ z : k', ∃ a b : k, z = algebraMap k k' a + θ * algebraMap k k' b := by
  have : FiniteDimensional k k' := Module.finite_of_finrank_pos (by omega)
  obtain ⟨θ, hθ⟩ : ∃ θ : k', θ ∉ Set.range (algebraMap k k') := by
    by_contra hc
    push Not at hc
    have : (⊥ : Subalgebra k k') = ⊤ := by
      rw [eq_top_iff]; intro z _; exact Algebra.mem_bot.2 (hc z)
    rw [Subalgebra.bot_eq_top_iff_finrank_eq_one] at this
    omega
  have li : LinearIndependent k ![(1 : k'), θ] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at e
    have ht : t = 0 := by
      by_contra ht
      apply hθ
      have ht' : algebraMap k k' t ≠ 0 := by simpa using ht
      refine ⟨-s / t, ?_⟩
      rw [map_div₀, map_neg, div_eq_iff ht']
      linear_combination -e
    subst ht
    simpa using e
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp [h])
  have b0 : b 0 = 1 := by simp [b]
  have b1 : b 1 = θ := by simp [b]
  refine ⟨θ, (Algebra.traceForm k k').dualBasis (traceForm_nondegenerate k k') b 1, ?_, ?_, fun z => ?_⟩
  · have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate k k') b 1 0
    rw [Algebra.traceForm_apply, b0, mul_one] at this
    simpa using this
  · have := LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate k k') b 1 1
    rw [Algebra.traceForm_apply, b1] at this
    simpa using this
  · refine ⟨b.repr z 0, b.repr z 1, ?_⟩
    conv_lhs => rw [← b.sum_repr z]
    rw [Fin.sum_univ_two, b0, b1, Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm θ]

section
variable (k : Type) [Field k] [NumberField k]

theorem mixedEmbedding_eq_sum_latticeBasis (y : k) : mixedEmbedding k y =
    ∑ i, (((integralBasis k).repr y i : ℚ) : ℝ) • mixedEmbedding.latticeBasis k i := by
  conv_lhs => rw [← (integralBasis k).sum_repr y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mixedEmbedding.latticeBasis_apply, Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  exact DFunLike.congr_fun (RingHom.ext_rat ((mixedEmbedding k).comp (algebraMap ℚ k))
    ((algebraMap ℝ (EE k)).comp (algebraMap ℚ ℝ))) _

theorem trace_mixedEmbedding₂ (x : k) : Algebra.trace ℝ (EE k) (mixedEmbedding k x) = ((Algebra.trace ℚ k x : ℚ) : ℝ) := by
  rw [Algebra.trace_eq_matrix_trace (mixedEmbedding.latticeBasis k), Algebra.trace_eq_matrix_trace (integralBasis k),
    Matrix.trace, Matrix.trace, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    mixedEmbedding.latticeBasis_apply, ← map_mul, mixedEmbedding_eq_sum_latticeBasis, Module.Basis.repr_sum_self]
end

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [AdeleTopologyProperties k] [AdeleTopologyProperties k']

theorem ext_iotaE_mixedEmbedding (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (x : k) :
    X.ιE (mixedEmbedding k x) = mixedEmbedding k' (algebraMap k k' x) := by
  rw [← (hb.alg x).1, ← X.inf, X.alg, (hb'.alg _).1]

theorem tr_rel (hb : AdeleComponentProperties k) (hb' : AdeleComponentProperties k') (X : Ext k k') (a : k') (e : EE k) :
    Algebra.trace ℝ (EE k') (mixedEmbedding k' a * X.ιE e) =
      Algebra.trace ℝ (EE k) (mixedEmbedding k (Algebra.trace k k' a) * e) := by
  have : (Algebra.trace ℝ (EE k')).comp ((LinearMap.mulLeft ℝ (mixedEmbedding k' a)).comp X.ιE.toLinearMap) =
      (Algebra.trace ℝ (EE k)).comp (LinearMap.mulLeft ℝ (mixedEmbedding k (Algebra.trace k k' a))) := by
    refine (mixedEmbedding.latticeBasis k).ext fun i => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, mixedEmbedding.latticeBasis_apply]
    rw [ext_iotaE_mixedEmbedding hb hb', ← map_mul, ← map_mul, trace_mixedEmbedding₂, trace_mixedEmbedding₂, ← Algebra.trace_trace (S := k) (T := k'),
      mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  exact DFunLike.congr_fun this e
end

end GeneralLinearForms.Proofs₂.QuadraticExtensionData
