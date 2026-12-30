import Gln.AutomorphicForms.GeneralLinear.NormTwist.Reduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.TwistedSatakeParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.LogNormDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.UnipotentInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantNormTwist₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LargePlaceSets GeneralLinearForms.NormTwist GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem logNormDet_mul_eq_add₄ (hl : IdeleLogNormProperties k) (a b : G k n) : lnd (a * b) = lnd a + lnd b := by
  unfold lnd; rw [map_mul, hl.mul]

theorem logNormDet_det (g : G k n) : lnd (GeneralLinearForms.Proofs₂.TwistsOfForms.dt g) = lnd g := by
  unfold lnd
  rw [GeneralLinearForms.Proofs₂.TwistsOfForms.dt_eq_dia_one_det, GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, pow_one]

theorem logNormDet_rational₄ (hl : IdeleLogNormProperties k) (γ : GL (Fin n) k) :
    lnd (GeneralLinearGroup.map (algebraMap k (Ad k)) γ : G k n) = 0 := by
  unfold lnd
  have e : GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap k (Ad k)) γ : G k n) =
      Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) := by
    ext1
    simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map]
    exact (RingHom.map_det (algebraMap k (Ad k)) γ.val).symm
  rw [e, hl.rat]

theorem logNormDet_unipotentBlock (hl : IdeleLogNormProperties k) {i : ℕ} (x : Blk n i → Ad k) : lnd (uni x : G k n) = 0 := by
  unfold lnd
  rw [GeneralLinearForms.Proofs₂.TwistsOfForms.det_uni, GeneralLinearForms.Proofs₂.LogNormDetLemmas.ideleLogNorm_one₆ hl]

theorem continuous_logNormDet₅ (hl : IdeleLogNormProperties k) : Continuous (lnd : G k n → ℝ) :=
  hl.cont.comp Matrix.GeneralLinearGroup.continuous_det

theorem norm_e (t x : ℝ) : ‖exp ((t : ℂ) * I * (x : ℂ))‖ = 1 := by
  have : (t : ℂ) * I * (x : ℂ) = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem cusp_tw (hl : IdeleLogNormProperties k) {φ : G k n → ℂ} (hf : IsCuspForm φ) (t : ℝ) :
    IsCuspForm fun g => φ g * exp ((t : ℂ) * I * lnd g) where
  cont := hf.cont.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_logNormDet₅ hl))))
  inv γ g := by
    rw [hf.inv, logNormDet_mul_eq_add₄ hl, logNormDet_rational₄ hl, zero_add]
  cen z := by
    obtain ⟨c, hc⟩ := hf.cen z
    refine ⟨c * exp ((t : ℂ) * I * lnd (blockScalarDiagonal n z : G k n)), fun g => ?_⟩
    rw [hc, logNormDet_mul_eq_add₄ hl, ofReal_add, mul_add, Complex.exp_add]
    ring
  bdd := by
    obtain ⟨C, h⟩ := hf.bdd
    refine ⟨C, fun g => ?_⟩
    rw [norm_mul, norm_e, mul_one]
    exact h g
  cusp i hi hin μ _ D hD g := by
    have e : (fun x : Blk n i → Ad k => φ (uni x * g) * exp ((t : ℂ) * I * lnd (uni x * g))) =
        fun x => φ (uni x * g) * exp ((t : ℂ) * I * lnd g) :=
      funext fun x => by rw [logNormDet_mul_eq_add₄ hl, logNormDet_unipotentBlock hl, zero_add]
    rw [e, MeasureTheory.integral_mul_const, hf.cusp i hi hin μ D hD g, zero_mul]
  ne := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf.ne
    exact Function.ne_iff.mpr ⟨x, mul_ne_zero hx (Complex.exp_ne_zero _)⟩

def normPowerCharacterGL1 (t : ℝ) : G k 1 → ℂ := fun h => exp ((t : ℂ) * I * lnd h)

theorem tw_eq (φ : G k n → ℂ) (t : ℝ) :
    GeneralLinearForms.Proofs₂.TwistsOfForms.tw φ (normPowerCharacterGL1 t) = fun g => φ g * exp ((t : ℂ) * I * lnd g) := by
  funext g
  simp only [GeneralLinearForms.Proofs₂.TwistsOfForms.tw, normPowerCharacterGL1, logNormDet_det]

theorem satake_normPower (hq1 : NumberFieldPlaces.St_q1) (hp : TwistsAndConjugates.UniformiserAndDetCompatibility) (hb : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k 1) (hl : IdeleLogNormProperties k)
    (v : Pl k) (t : ℝ) : Sat v (normPowerCharacterGL1 (k := k) t) {qs v ((t : ℂ) * I)} := by
  have hK : ∀ κ ∈ KO v 1, ∀ g, normPowerCharacterGL1 (k := k) t (g * finitePlaceEmbedding v κ) = normPowerCharacterGL1 t g := fun κ hκ g => by
    simp only [normPowerCharacterGL1]
    rw [logNormDet_mul_eq_add₄ hl, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_jFin_eq_zero hC hl v κ (GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ hb v κ hκ), add_zero]
  refine ⟨rfl, hK, fun ϖ hϖ i hi g => ?_⟩
  have hq : 0 < q v := by linarith [(hq1 k).1 v]
  interval_cases i
  · rw [((hp k 1 v).2.2.2.2.2 (normPowerCharacterGL1 t) ϖ hK g).2]
    simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  · rw [((hp k 1 v).2.2.2.2.2 (normPowerCharacterGL1 t) ϖ hK g).1]
    simp only [normPowerCharacterGL1]
    rw [logNormDet_mul_eq_add₄ hl, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_jFin_eq_log_norm_det hC hl v (blockScalarDiagonal 1 ϖ), GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, pow_one]
    have hn : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
    rw [hn, _root_.zpow_neg, zpow_one, Real.log_inv]
    have e : exp ((t : ℂ) * I * ((lnd g + -Real.log (q v) : ℝ) : ℂ)) =
        qs v ((t : ℂ) * I) * exp ((t : ℂ) * I * lnd g) := by
      unfold qs
      rw [cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← ofReal_log hq.le, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [e]
    simp [Multiset.esymm, Multiset.powersetCard_one]

theorem main : NormTwistReduction := by
  intro hq1 hp hbas hcmp hln hsh F _ _ f S a t ha
  refine ⟨⟨f.n, f.pos, fun g => f.φ g * exp ((t : ℂ) * I * lnd g), cusp_tw (hln F) f.cusp t⟩, rfl,
    fun v hv => ?_, fun τ l hl => hsh F f.n f.φ ((t : ℂ) * I) τ l hl⟩
  show Sat v (fun g => f.φ g * exp ((t : ℂ) * I * lnd g)) ((a v).map (· * qs v ((t : ℂ) * I)))
  rw [← tw_eq f.φ t]
  exact GeneralLinearForms.Proofs₂.TwistsOfForms.tw_sat hp v (ha v hv) (satake_normPower hq1 hp (hbas F) (hcmp F 1) (hln F) v t)

end GeneralLinearForms.Proofs₂.DeterminantNormTwist₂
