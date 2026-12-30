import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformInfinitePlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.EigenformInKernelSpace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ClassicalMaassForms

theorem main : ArchimedeanModels.KernelAnnihilationTransfer → AnnihilatedVectorsGoodSpace → GoodSpaceContainsEigenform → EigenformOfArchimedeanKernels := by
  intro trf ekil ee k _ _ _ _ 𝕜 _ _ _ μ ι _ A f i 𝓕 T a hμ hK hkil hT
  obtain ⟨P, good, hP⟩ := ekil k 𝕜 μ ι A f.n i 𝓕 hμ hK
  obtain ⟨C, hC⟩ := f.cusp.bdd
  obtain ⟨w₁, h, S, b, M, u, hw, ho⟩ := ee k f T a P
    (BoundedContinuousFunction.ofNormedAddCommGroup f.φ f.cusp.cont C hC) good rfl
    ((hP _).2 hkil) hT
  refine ⟨w₁, h, S, b, M, u, ho, fun v hv F hF g => ?_⟩
  obtain ⟨-, hp, -, hM, hL, -⟩ := ho
  have cl : InCuspidalClass ⟨f.n, f.pos, w₁, h⟩ (⇑w₁ : G k f.n → ℂ) := by
    refine ⟨h, ?_, M, hM, hL⟩
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    exact ⟨_, hp v (by simpa using hv), hp v (by simpa using hv)⟩
  exact trf k 𝕜 μ ι A ⟨f.n, f.pos, w₁, h⟩ hμ i F w₁ (hK F hF) cl ((hP w₁).1 hw F hF) v hv g

end GeneralLinearForms.Proofs₂.EigenformInKernelSpace
