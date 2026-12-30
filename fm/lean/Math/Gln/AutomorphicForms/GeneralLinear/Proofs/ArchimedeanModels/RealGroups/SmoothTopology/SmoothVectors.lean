import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothTopology.DerivativeStability
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpProducts

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanSmoothVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothDerivativeStability

theorem main : SmoothVectors₃.AllRightTranslationProperties → SmoothVectorSmoothAtEachPlace := by
  intro _ k _ _ _ 𝕜 _ ι _ A n v hv
  have hw : ∀ w, ∃ u : AdelicBoundedContinuous k n, IsSmoothVector₃ u ∧ archVectorFieldWord A w v = ⇑u := by
    intro w
    induction w with
    | nil => exact ⟨v, hv, rfl⟩
    | cons p w ih =>
      obtain ⟨u, hu, e⟩ := ih
      refine ⟨vectorDerivative (RepresentationAtInfinitePlace A p.1) p.2 u, smooth_derivedAction A p.1 hu p.2, ?_⟩
      show lie (jA A p.1) (RealBasisMatrix₂ 𝕜 p.2) (archVectorFieldWord A w v) = _
      rw [e, coe_derivedAction_eq_lie A p.1 hu]
  intro w
  obtain ⟨u, hu, e⟩ := hw w
  rw [e]
  exact ⟨u.continuous, ⟨‖u‖, fun g => u.norm_coe_le_norm g⟩, fun i => smoothAt_place A i hu⟩

end GeneralLinearForms.Proofs₂.ArchimedeanSmoothVectors
