import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

theorem s_setting (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] : St_setting k := by
  have B := Main.Top.s_converseTheoremPreliminaries_St_base
  have : TrivialFieldCondition k := ⟨trivial⟩
  have := (Main.Top.numberFieldPlaces_residueCard_holds k).2.1
  obtain ⟨A, hA⟩ := Main.Top.s_ArchimedeanParameters_St_arC k
  obtain ⟨μ, hμ⟩ := Main.Top.s_ArchimedeanParameters_St_sd.2
  obtain ⟨Φ, hΦ⟩ := Main.Top.s_ArchimedeanParameters_St_phC k _ A μ hμ
  obtain ⟨D, hD⟩ := B.dif k
  obtain ⟨u, hu⟩ := (Proofs₂.WhittakerBasePoint.ev_norm (B.bas k) D).exists
  obtain ⟨ϖ, hϖ⟩ := Proofs₂.UniformiserCompatibilityProof.unif_exists u
  refine ⟨⟨A, hA, μ, hμ, Φ, hΦ, u, _, ϖ, Proofs₂.LocalAdditiveCharacterLevel.characterLevel_at (B.bas k) D hD u ϖ hϖ, hϖ, ?_⟩⟩
  rw [← norm_mul, ← Units.val_mul, inv_mul_cancel_right]
  exact hu

end GeneralLinearForms.OneLevel
