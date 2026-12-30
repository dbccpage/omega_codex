import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.SliceLemma

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {i l : ℕ}

def traceFormFunctional (m₁ : Mx i 𝕜) : (Mx l 𝕜 × Mx i 𝕜) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun p => 2 * Real.pi * dd 𝕜 * RCLike.re (of p.2 * of m₁).trace
    map_add' := fun p q => by
      show 2 * Real.pi * dd 𝕜 * RCLike.re ((of p.2 + of q.2) * of m₁).trace = _
      rw [Matrix.add_mul, Matrix.trace_add, map_add]; ring
    map_smul' := fun c p => by
      show 2 * Real.pi * dd 𝕜 * RCLike.re ((c • of p.2) * of m₁).trace = _
      rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re]; simp; ring }

theorem main : SchwartzPartialIntegral → SchwartzMulCharacter → SchwartzSlices := by
  intro hsint hsek 𝕜 _ _ _ μ hμ i l X
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have j1 : (Measure.pi fun _ : Fin i => μ).IsAddHaarMeasure := inferInstance
  have j2 : SigmaFinite (Measure.pi fun _ : Fin i => μ) := inferInstance
  have j3 : (muM μ i i).IsAddHaarMeasure := by unfold muM; infer_instance
  refine ⟨fun m₂ => ?_, fun m₁ => ?_⟩
  · have hg : Function.HasTemperateGrowth fun m : Mx i 𝕜 => ((m, m₂) : Mx i 𝕜 × Mx l 𝕜) := by
      have : (fun m : Mx i 𝕜 => ((m, m₂) : Mx i 𝕜 × Mx l 𝕜)) = fun m => ContinuousLinearMap.inl ℝ (Mx i 𝕜) (Mx l 𝕜) m + (0, m₂) := by
        funext m; simp
      rw [this]
      exact (ContinuousLinearMap.inl ℝ (Mx i 𝕜) (Mx l 𝕜)).hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)
    have ha : AntilipschitzWith 1 fun m : Mx i 𝕜 => ((m, m₂) : Mx i 𝕜 × Mx l 𝕜) := by
      refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
      simp [Prod.dist_eq]
    exact ⟨SchwartzMap.compCLMOfAntilipschitz ℂ hg ha X, fun m₁ => rfl⟩
  · let X' : 𝓢(Mx l 𝕜 × Mx i 𝕜, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.prodComm ℝ (Mx l 𝕜) (Mx i 𝕜)) X
    obtain ⟨Z, hZ⟩ := hsek _ X' (traceFormFunctional m₁)
    obtain ⟨-, Y, hY⟩ := hsint (Mx l 𝕜) (Mx i 𝕜) (muM μ i i) Z
    refine ⟨Y, fun m₂ => ?_⟩
    rw [hY]
    unfold FirstBlockFourierTransform MatrixFourierTransform₂
    congr 1; funext m
    rw [hZ]
    show X (m, m₂) * _ = X (m, m₂) * _
    congr 1
    unfold ek
    congr 1
    show (((2 * Real.pi * dd 𝕜 * RCLike.re (of m * of m₁).trace : ℝ)) : ℂ) * I = _
    push_cast; ring

end GeneralLinearForms.Proofs₂.PartialFourierTransform
