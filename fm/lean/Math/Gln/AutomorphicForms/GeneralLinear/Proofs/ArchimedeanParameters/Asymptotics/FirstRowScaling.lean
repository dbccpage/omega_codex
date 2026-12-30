import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Asymptotics.IntegralContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.CharacterNorm
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.OrderOfZero.Main
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.UniformOpenCellSection

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTorusAsymptotics
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.ModulusPowerProductNorm GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def sc (t : 𝕜) (v : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 :=
  fun p => (if p.1.1.val = 0 then t else 1) * v p

def ScaledJacquetIntegrand (c : 𝕜) (f : GL (Fin n) 𝕜 → ℂ) (y : 𝕜 × GL (Fin n) 𝕜) (v : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) : ℂ :=
  f (wl n * nN v * y.2) * ek (-(c * sup 0 (nN (sc y.1 v))))

lemma continuous_addChar : Continuous (ek : 𝕜 → ℂ) := by
  unfold ek
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp RCLike.continuous_re))

lemma sup_cont : Continuous (sup 0 : GL (Fin n) 𝕜 → 𝕜) := by
  unfold sup
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  split_ifs
  · exact Units.continuous_val.matrix_elem a b
  · exact continuous_const

lemma continuous_uncurry_Ph (c : 𝕜) (f : GL (Fin n) 𝕜 → ℂ) (hf : Continuous f) : Continuous (Function.uncurry (ScaledJacquetIntegrand c f)) := by
  unfold Function.uncurry ScaledJacquetIntegrand
  refine (hf.comp ((continuous_const.mul (nN_cont.comp continuous_snd)).mul (continuous_snd.comp continuous_fst))).mul
    (continuous_addChar.comp (continuous_const.mul (sup_cont.comp (nN_cont.comp ?_))).neg)
  unfold sc
  refine continuous_pi fun p => ?_
  split_ifs
  · exact (continuous_fst.comp continuous_fst).mul ((continuous_apply p).comp continuous_snd)
  · exact continuous_const.mul ((continuous_apply p).comp continuous_snd)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

end GeneralLinearForms.Proofs₂.WhittakerTorusAsymptotics
