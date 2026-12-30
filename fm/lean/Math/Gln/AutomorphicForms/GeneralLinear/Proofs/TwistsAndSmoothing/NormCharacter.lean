import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.TwistedSatakeParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.LogNormDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DetTwistProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.TwistsAndSmoothing

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lnd_eq_zero_of_near (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) {M : (Ad k)ˣ} (y : G k n) (hy : Near Set.univ 0 M y) :
    lnd y = 0 := by
  have hinf : glInfiniteComponent y = 1 := Units.ext (by rw [Units.val_one]; exact sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
  unfold lnd
  rw [hl.fin (GeneralLinearGroup.det y) ∅ ?_ ?_, Finset.sum_empty]
  · rw [GeneralLinearForms.Proofs₂.LogNormDetLemmas.infiniteComponent_det₂, hinf]; simp
  · intro v _
    rw [GeneralLinearForms.Proofs₂.LogNormDetLemmas.finiteComponent_det₂]
    exact GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ hb v _ (hy.2.2 v).1

theorem logNormDet_detGLOne (g : G k n) : lnd (GeneralLinearForms.Proofs₂.TwistsOfForms.dt g) = lnd g := by
  unfold lnd
  rw [GeneralLinearForms.Proofs₂.TwistsOfForms.dt_eq_dia_one_det, GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, pow_one]

def normPowerGLOne (x : ℝ) : G k 1 → ℂ := fun h => (Real.exp (-x * lnd h) : ℂ)

theorem tw_eq (φ : G k n → ℂ) (x : ℝ) :
    GeneralLinearForms.Proofs₂.TwistsOfForms.tw φ (normPowerGLOne x) = fun g => φ g * Real.exp (-x * lnd g) := by
  funext g
  simp only [GeneralLinearForms.Proofs₂.TwistsOfForms.tw, normPowerGLOne, logNormDet_detGLOne]

theorem satake_psx (hq1 : NumberFieldPlaces.St_q1) (hp : TwistsAndConjugates.UniformiserAndDetCompatibility) (hb : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k 1) (hl : IdeleLogNormProperties k)
    (ho : OmApi k 1) (v : Pl k) (x : ℝ) : Sat v (normPowerGLOne (k := k) x) {((q v ^ x : ℝ) : ℂ)} := by
  have hK : ∀ κ ∈ KO v 1, ∀ g, normPowerGLOne (k := k) x (g * finitePlaceEmbedding v κ) = normPowerGLOne x g := fun κ hκ g => by
    simp only [normPowerGLOne]
    rw [ho.lnd.2.1, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_jFin_eq_zero hC hl v κ (GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ hb v κ hκ), add_zero]
  refine ⟨rfl, hK, fun ϖ hϖ i hi g => ?_⟩
  have hq : 0 < q v := by linarith [(hq1 k).1 v]
  interval_cases i
  · rw [((hp k 1 v).2.2.2.2.2 (normPowerGLOne x) ϖ hK g).2]
    simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  · rw [((hp k 1 v).2.2.2.2.2 (normPowerGLOne x) ϖ hK g).1]
    simp only [normPowerGLOne]
    rw [ho.lnd.2.1, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_jFin_eq_log_norm_det hC hl v (blockScalarDiagonal 1 ϖ), GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, pow_one]
    have hn : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
    rw [hn, _root_.zpow_neg, zpow_one, Real.log_inv]
    have e : Real.exp (-x * (lnd g + -Real.log (q v))) = q v ^ x * Real.exp (-x * lnd g) := by
      rw [Real.rpow_def_of_pos hq, ← Real.exp_add]; ring_nf
    rw [e]
    simp [Multiset.esymm, Multiset.powersetCard_one]

end GeneralLinearForms.Proofs₂.DetTwistProof
