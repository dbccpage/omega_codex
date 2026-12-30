import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ClassPreservation.SatakeParameters

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealClassPreservation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (cw IGc_iff_integrable_cw)
open GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace (cont_uni)

theorem main : FiniteAndInfiniteElementsCommute → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_cusp → SymmetricFunctions.St_cos → IntegrableKernelPreservesClass := by
  intro hF hcmp hav hcu hcos k _ _ _ _ 𝕜 _ _ _ μ ι _ A f i F hμ _ hIG w hw
  have hcm := hcmp k f.n
  have hI := (IGc_iff_integrable_cw μ F).1 hIG
  have lev : ∀ M, Lev Set.univ M w → Lev Set.univ M (cJ μ A i F w) := fun M hM y g hy => by
    have h1 : glInfiniteComponent y = 1 := by
      have := norm_le_zero_iff.1 hy.1
      exact Units.ext (sub_eq_zero.1 this)
    rw [right μ A i F hF w y h1, placeConvolution_eq_integral_groupMeasure]
    simp only [hM y _ hy]
  refine ⟨?_, lev⟩
  obtain ⟨hc, hS, M, hM, hL⟩ := hw
  obtain ⟨C, hC⟩ := hc.bdd
  by_cases h0 : cJ μ A i F w = 0
  · exact Or.inl h0
  have hCu := (hcu k f.n w).1 hc
  have hJ : IsCuspForm (cJ μ A i F w) := by
    refine (hcu k f.n _).2 (J_cont hcm hI hc.cont hC) ⟨fun γ g hγ => ?_, fun j h1 h2 g => ?_⟩ (fun z => ?_) ⟨_, J_bd hcm hI hc.cont hC⟩ h0
    · have := left μ A i F w (rat γ) 1 (fun g => by rw [hCu.1 γ g hγ, one_mul]) g
      rwa [one_mul] at this
    · exact J_avg hcm hI hc.cont hC (hav k _) uni cont_uni g (hCu.2 j h1 h2)
    · obtain ⟨c, h⟩ := hc.cen z
      exact ⟨c, left μ A i F w _ c h⟩
  refine Or.inr ⟨hJ, ?_, M, hM, lev M hL⟩
  refine hS.mono fun v => ?_
  rintro ⟨a, h1, h2⟩
  exact ⟨a, h1, J_sat hcm hI hc.cont hC hF hcos v a h2⟩

end GeneralLinearForms.Proofs₂.RealClassPreservation
