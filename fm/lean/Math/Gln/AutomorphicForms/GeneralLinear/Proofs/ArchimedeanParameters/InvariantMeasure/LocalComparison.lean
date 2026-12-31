import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuotientMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.EnumerationOfPlaces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantMeasureLocalComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem main : ArchimedeanParameters.ArchimedeanGLProductIdentification → ArchimedeanRankinSelberg.St_hg → ArchimedeanGLHaarIsProduct := by
  intro hS hg k _ _ 𝕜 _ _ _ ι _ A μ hμ m lam hlam
  obtain ⟨hb, hc, hq, -⟩ := hS k 𝕜 ι A m
  obtain ⟨hf, h0, hinv, -, -⟩ := hg 𝕜 μ hμ m
  have hl : (ArchimedeanRankinSelberg.mG μ m).IsMulLeftInvariant := ⟨fun g => (hinv g).1⟩
  have ho : (ArchimedeanRankinSelberg.mG μ m).IsOpenPosMeasure := by
    have : NeZero (ArchimedeanRankinSelberg.mG μ m) := ⟨h0⟩
    exact isOpenPosMeasure_of_mulLeftInvariant_of_regular
  have hH : (ArchimedeanRankinSelberg.mG μ m).IsHaarMeasure := {}
  have hsf : SigmaFinite (ArchimedeanRankinSelberg.mG μ m) := inferInstance
  have hP : (Measure.pi fun _ : ι => ArchimedeanRankinSelberg.mG μ m).IsHaarMeasure := Measure.pi.isHaarMeasure _
  let f : GL (Fin m) (EE k) →* (ι → GL (Fin m) 𝕜) :=
    { toFun := gP A, map_one' := funext fun i => map_one _, map_mul' := fun x y => funext fun i => map_mul _ _ _ }
  let e : GL (Fin m) (EE k) ≃* (ι → GL (Fin m) 𝕜) := MulEquiv.ofBijective f hb
  have hes : (e.symm : (ι → GL (Fin m) 𝕜) → GL (Fin m) (EE k)) = gQ A := by
    funext x
    apply hb.1
    have h1 : gP A (e.symm x) = x := e.apply_symm_apply x
    have h2 : gP A (gQ A x) = x := Function.invFun_eq (hb.2 x)
    rw [h1, h2]
  have hL : (lam.map e).IsHaarMeasure := MulEquiv.isHaarMeasure_map lam e hc (hes ▸ hq)
  refine ⟨((Measure.haarScalarFactor (lam.map e) (Measure.pi fun _ : ι => ArchimedeanRankinSelberg.mG μ m) : NNReal) : ℝ),
    NNReal.coe_pos.2 (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _), ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact Measure.isMulLeftInvariant_eq_smul (lam.map e) (Measure.pi fun _ : ι => ArchimedeanRankinSelberg.mG μ m)

end GeneralLinearForms.Proofs₂.InvariantMeasureLocalComparison
