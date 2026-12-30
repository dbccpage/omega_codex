import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EulerProducts
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProjectionFormula

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeakTransferEulerProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.WeakTransferTowers

theorem main : WhittakerExponentBound.St_cL → WhittakerExponentBound.St_cIv → ArchimedeanConverse.InducedParameterProjectionFormula → WeakTransferTowers.EulerProductLiftInduction := by
  intro hcL hcIv hqP F E _ _ _ _ _ S S' a b L hO hE s hs
  have h := hE s hs
  have h1 : LR S' (fun w => ten (res E a w) (iv b w)) (characterBaseChange E (fun _ : Pl F => (1 : ℂ))) s (L s) := by
    unfold LR
    convert h using 3
    simp [characterBaseChange]
    rfl
  have h2 := hcL F E S S' _ _ s (L s) hO h1
  unfold LR at h2
  convert h2 using 4 with v
  · have e1 := hqP F E a (iv b) v.1
    have e2 := congrFun (hcIv F E b) v.1
    have e3 : (WhittakerExponentBound.ind E b v.1).map (·⁻¹) = WhittakerExponentBound.ind E (iv b) v.1 := e2
    rw [e3]
    exact e1
  · simp
end GeneralLinearForms.Proofs₂.WeakTransferEulerProducts
