import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.NormCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.HeckeStability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.KernelIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.RealScalarMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.SmoothedTwistedCuspForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def ps (c : ℂ) : G k 1 → ℂ := fun h => exp (c * lnd h)
def tw (c : ℂ) (F : G k m → ℂ) : G k m → ℂ := fun g => F g * exp (c * lnd g)

theorem tw_eq (F : G k m → ℂ) (c : ℂ) : GeneralLinearForms.Proofs₂.TwistsOfForms.tw F (ps c) = tw c F := by
  funext g
  simp only [GeneralLinearForms.Proofs₂.TwistsOfForms.tw, ps, tw, GeneralLinearForms.Proofs₂.DetTwistProof.logNormDet_detGLOne]

theorem sat_ps (hp : TwistsAndConjugates.UniformiserAndDetCompatibility) (hb : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k 1) (hl : IdeleLogNormProperties k)
    (ho : OmApi k 1) (v : Pl k) (c : ℂ) : Sat v (ps (k := k) c) {exp (-c * Real.log (q v))} := by
  have hK : ∀ κ ∈ KO v 1, ∀ g, ps (k := k) c (g * finitePlaceEmbedding v κ) = ps c g := fun κ hκ g => by
    simp only [ps]
    rw [ho.lnd.2.1, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_jFin_eq_zero hC hl v κ (GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ hb v κ hκ), add_zero]
  refine ⟨rfl, hK, fun ϖ hϖ i hi g => ?_⟩
  interval_cases i
  · rw [((hp k 1 v).2.2.2.2.2 (ps c) ϖ hK g).2]
    simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  · rw [((hp k 1 v).2.2.2.2.2 (ps c) ϖ hK g).1]
    simp only [ps]
    rw [ho.lnd.2.1, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_jFin_eq_log_norm_det hC hl v (blockScalarDiagonal 1 ϖ), GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, pow_one]
    have hn : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
    rw [hn, _root_.zpow_neg, zpow_one, Real.log_inv]
    have e : exp (c * ((lnd g + -Real.log (q v) : ℝ) : ℂ)) = exp (-c * Real.log (q v)) * exp (c * lnd g) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [e]
    simp [Multiset.esymm, Multiset.powersetCard_one]

theorem tw_sat (hb : St_base) (v : Pl k) (c : ℂ) {F : G k m → ℂ} {a : Multiset ℂ} (h : Sat v F a) :
    Sat v (tw c F) (a.map (· * exp (-c * Real.log (q v)))) := by
  rw [← tw_eq]
  exact GeneralLinearForms.Proofs₂.TwistsOfForms.tw_sat hb.uniformiserAndDetCompatibility₂ v h (sat_ps hb.uniformiserAndDetCompatibility₂ (hb.bas k) (hb.cmp k 1) (hb.ln k) (hb.om k 1) v c)

theorem tw_cont (hb : St_base) (c : ℂ) {F : G k m → ℂ} (h : Continuous F) : Continuous (tw c F) :=
  h.mul (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp (hb.om k m).lnd.1)))

theorem cu_tw_of_cu [AdeleTopologyProperties k] (hb : St_base) (c : ℂ) {F : G k m → ℂ} (h : IsCuspidalFunction₂ F) : IsCuspidalFunction₂ (tw c F) := by
  refine ⟨fun γ g hγ => ?_, fun i hi hi' g => ?_⟩
  · simp only [tw]; rw [h.1 γ g hγ, GeneralLinearForms.Proofs₂.CentralAverage.logNormDet_rat_mul (hb.om k m)]
  · simp only [tw, GeneralLinearForms.Proofs₂.CentralAverage.logNormDet_unipotent_mul₂ (hb.ln k) (hb.om k m)]
    unfold avg
    rw [integral_mul_const]
    have := h.2 i hi hi' g
    unfold avg at this
    rw [this, zero_mul]

theorem tw_lev (hb : St_base) (c : ℂ) {M : (Ad k)ˣ} {F : G k m → ℂ} (h : Lev Set.univ M F) : Lev Set.univ M (tw c F) := by
  intro y g hy
  simp only [tw]
  rw [h y g hy, (hb.om k m).lnd.2.1, GeneralLinearForms.Proofs₂.DetTwistProof.lnd_eq_zero_of_near (hb.bas k) (hb.ln k) y hy, add_zero]

theorem lnd_dia_eq_rank_mul_ln (hb : St_base) (z : (Ad k)ˣ) : lnd (blockScalarDiagonal m z : G k m) = m * ln z := by
  unfold lnd
  rw [GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, GeneralLinearForms.Proofs₂.CentralAverage.logNorm_pow₂ (hb.ln k)]

theorem tw_cen (hb : St_base) (c : ℂ) {F : G k m → ℂ} {z : (Ad k)ˣ} {w : ℂ} (h : ∀ g, F (blockScalarDiagonal m z * g) = w * F g) (g : G k m) :
    tw c F (blockScalarDiagonal m z * g) = w * exp (c * (m * ln z)) * tw c F g := by
  simp only [tw]
  rw [h, (hb.om k m).lnd.2.1, lnd_dia_eq_rank_mul_ln hb]
  push_cast
  rw [mul_add, Complex.exp_add]; ring

theorem tw_mul_right_of_lnd_eq_zero (hb : St_base) (c : ℂ) (F : G k m → ℂ) (u : G k m) (hu : lnd u = 0) :
    tw c (fun x => F (x * u)) = fun x => tw c F (x * u) := by
  funext x
  simp only [tw]
  rw [(hb.om k m).lnd.2.1, hu, add_zero]

theorem tw_add (c : ℂ) (F H : G k m → ℂ) : tw c (F + H) = tw c F + tw c H := by
  funext x; simp only [tw, Pi.add_apply, add_mul]

theorem tw_smul (c a : ℂ) (F : G k m → ℂ) : tw c (a • F) = a • tw c F := by
  funext x; simp only [tw, Pi.smul_apply, smul_eq_mul, mul_assoc]

end GeneralLinearForms.GodementJacquet.SmoothedTwistedCuspForms
