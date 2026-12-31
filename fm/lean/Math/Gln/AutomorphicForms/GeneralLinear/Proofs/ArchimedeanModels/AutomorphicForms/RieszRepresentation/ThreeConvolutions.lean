import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelAdjoints

open Complex MeasureTheory Filter
open scoped Classical ComplexConjugate Topology

namespace GeneralLinearForms.Proofs₂.RieszRepresentationComplexKernels
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

theorem main : RieszRepresentationWithSmoothing → GeneralLinearForms.ConverseTheoremPreliminaries.SliceMeasureIntegration → AdjointOfDifferentiableKernel → KernelProductAdjointPair → GodementBoundForComplexKernels → FiniteRegularityRieszRepresentation := by
  intro rzP slz cks cjV god3 k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 ρ hμ hU hV
  haveI : IsFiniteMeasure (mu0 k f.n) := (slz k f.n f.pos).1
  obtain ⟨N₀, hN⟩ := god3 k 𝕜 μ ι A f M 𝒰 ρ hμ hU
  refine ⟨N₀, fun F hF => ?_⟩
  obtain ⟨C, hC⟩ := hN (fun i x => conj (F i x⁻¹)) fun i => (cks 𝕜 μ f.n N₀ ρ (F i) hμ (hF i)).1
  obtain ⟨T, T', hT, hT', hadj⟩ := cjV k 𝕜 μ ι A f M 𝒰 𝒱 hμ hU hV F fun i => (cks 𝕜 μ f.n N₀ ρ (F i) hμ (hF i)).2
  have hle : 𝒱 ≤ 𝒰 := fun v hv => ((hV v).1 hv).1
  refine ⟨max C 0 * √((mu0 k f.n).real Set.univ), fun Λ C' hC0 hΛ => ?_⟩
  let LL : 𝒱 →ₗ[ℂ] ℂ :=
    { toFun := fun b => Λ (b.1 : G k f.n → ℂ)
      map_add' := fun a b => by
        show Λ ((a.1 + b.1 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = _
        rw [BoundedContinuousFunction.coe_add, map_add]
      map_smul' := fun c b => by
        show Λ ((c • b.1 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = _
        have : ((c • b.1 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = c • (b.1 : G k f.n → ℂ) := rfl
        rw [this, map_smul]; rfl }
  obtain ⟨p, hp, hpe, hpn⟩ := rzP (G k f.n) (mu0 k f.n) 𝒰 𝒱 T T' LL (max C 0) C' hU.1 hle (le_max_right _ _)
    (fun b => by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun g => ?_
      rw [hT']
      refine (hC b.1 (hle b.2) g).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (integral_nonneg fun g => norm_nonneg _))
    (fun a b => hadj a b) hC0 (fun b => hΛ b.1 b.2)
  refine ⟨p, hp, fun b hb => ?_, hpn⟩
  have h1 := hpe ⟨b, hb⟩
  have h2 : LL (T ⟨b, hb⟩) = Λ (complexKernelOperatorProd μ A F b) := by
    show Λ ((T ⟨b, hb⟩).1 : G k f.n → ℂ) = _
    rw [hT]
  rw [← h2]; exact h1

end GeneralLinearForms.Proofs₂.RieszRepresentationComplexKernels
