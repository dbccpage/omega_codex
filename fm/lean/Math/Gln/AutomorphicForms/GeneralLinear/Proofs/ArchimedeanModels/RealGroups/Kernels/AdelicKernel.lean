import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.AdelicKernels
import Gln.AutomorphicForms.GeneralLinear.Proofs.KernelsHeckeCharacters.Kernel

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanAdelicKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.ConvolutionKernelProperties

theorem main : ConverseTheoremPreliminaries.St_base → ArchimedeanModels.LevelKernelWithSmallSupportExists := fun b k _ _ m M U hU => by
  have hU' : U ∈ comap (Units.val : GL (Fin m) (EE k) → Matrix (Fin m) (Fin m) (EE k)) (𝓝 1) := by
    have := (Units.isOpenEmbedding_val (R := Matrix (Fin m) (Fin m) (EE k))).nhds_eq_comap 1
    rw [Units.val_one] at this
    exact this.ge hU
  obtain ⟨V, hV, hVU⟩ := hU'
  obtain ⟨ε, e0, hε⟩ := Metric.mem_nhds_iff.1 hV
  set e := min (ε / 2) (1 / 2) with he
  have ep : 0 < e := lt_min (by positivity) (by norm_num)
  have e2 : e ≤ 1 / 2 := min_le_right _ _
  have mp : (0 : ℝ) < m + 1 := by positivity
  have q1 : e / (m + 1) ≤ 1 := by rw [div_le_one mp]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have q0 : 0 < e / (m + 1) := div_pos ep mp
  obtain ⟨h1, h2⟩ := isKernel_and_near_of_ne_zero (b.bas k) b.box (b.cmp k m) M (r := (e / (m + 1)) ^ 2) (e := e) (by positivity)
    (pow_le_one₀ q0.le q1) e2 fun X hX => by
      refine (ConvolutionKernelProperties.opNorm_le_mul_sqrt_sumSq X).trans ?_
      have : √(T X) ≤ e / (m + 1) := (Real.sqrt_le_left q0.le).2 hX.le
      calc (m : ℝ) * √(T X) ≤ m * (e / (m + 1)) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)
        _ = e * (m / (m + 1)) := by ring
        _ ≤ e * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one mp]; linarith) ep.le
        _ = e := mul_one e
  refine ⟨_, h1, fun y hy => hVU (hε ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact lt_of_le_of_lt ((h2 y hy).1.trans (min_le_left _ _)) (by linarith)

end GeneralLinearForms.Proofs₂.ArchimedeanAdelicKernel
