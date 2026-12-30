import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionOperators.InnerProductFormula

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionIntegralMembership
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem main : SmoothVectors₃.AllRightTranslationProperties → ClassAdmissibility.ClassInnerProductProperties → ConverseTheoremPreliminaries.SliceMeasureIntegration → ArchimedeanWhittakerIntegrals.St_hg → KernelOperatorPreservesInvariantSpace := by
  intro _ hip hs hg k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 hμ hCS i F hF v hv
  obtain ⟨h1, _, hc, hst⟩ := hCS.2 v hv
  refine ⟨⟨GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.U0 μ A i F v, ?_, GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.U0_apply μ A i hF v hc⟩, fun w hw => ?_⟩
  · exact int_mem 𝒰 hCS.1 fun h => 𝒰.smul_mem _ (hst (A.infinitePlaceEmbedding₃ i h))
  · obtain ⟨ν, _, _, hinv, hν⟩ := hg 𝕜 μ hμ f.n
    have := (hs k f.n f.pos).1
    have hcf := hw.choose
    obtain ⟨C, hC⟩ := hcf.bdd
    have hFi : IGc μ F := by simpa using hF.2 0
    rw [L1 μ A i hF.1 hFi v hcf.cont hC, L2 μ A i ν (fun F => (hν F).2) hF.1 hFi v hcf.cont hC]
    congr 1
    funext x
    congr 1
    rcases h1 with rfl | h1
    · simp [ip]
    · exact (hip k f v w h1 hw).2.1 _

end GeneralLinearForms.Proofs₂.ConvolutionIntegralMembership
