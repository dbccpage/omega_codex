import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.EigenformAdelic
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.NormCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaassDeterminantTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem logNormDet_mul₃ (hl : IdeleLogNormProperties k) (a b : G k n) : lnd (a * b) = lnd a + lnd b := by
  unfold lnd; rw [map_mul, hl.mul]

theorem logNormDet_rational₂ (hl : IdeleLogNormProperties k) (γ : GL (Fin n) k) :
    lnd (GeneralLinearGroup.map (algebraMap k (Ad k)) γ : G k n) = 0 := by
  unfold lnd
  have e : GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap k (Ad k)) γ : G k n) =
      Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) := by
    ext1
    simp only [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map]
    exact (RingHom.map_det (algebraMap k (Ad k)) γ.val).symm
  rw [e, hl.rat]

theorem logNormDet_blockUnipotent (hl : IdeleLogNormProperties k) {i : ℕ} (x : Blk n i → Ad k) : lnd (uni x : G k n) = 0 := by
  unfold lnd
  rw [GeneralLinearForms.Proofs₂.TwistsOfForms.det_uni, GeneralLinearForms.Proofs₂.LogNormDetLemmas.ideleLogNorm_one₆ hl]

theorem continuous_logNormDet₃ (hl : IdeleLogNormProperties k) : Continuous (lnd : G k n → ℝ) :=
  hl.cont.comp Matrix.GeneralLinearGroup.continuous_det

theorem norm_e (t x : ℝ) : ‖exp ((t : ℂ) * (x : ℂ) * I)‖ = 1 := by
  have : (t : ℂ) * (x : ℂ) * I = ((t * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem e_cont (hl : IdeleLogNormProperties k) (u : ℝ) : Continuous fun g : G k n => exp ((u : ℂ) * lnd g * I) :=
  Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_logNormDet₃ hl))).mul continuous_const)

theorem cusp_tw (hl : IdeleLogNormProperties k) {φ : G k n → ℂ} (hf : IsCuspForm φ) (t : ℝ) : IsCuspForm (ClassicalMaassForms.tw t φ) where
  cont := hf.cont.mul (e_cont hl t)
  inv γ g := by
    unfold ClassicalMaassForms.tw
    rw [hf.inv, logNormDet_mul₃ hl, logNormDet_rational₂ hl, zero_add]
  cen z := by
    obtain ⟨c, hc⟩ := hf.cen z
    refine ⟨c * exp ((t : ℂ) * lnd (blockScalarDiagonal n z : G k n) * I), fun g => ?_⟩
    unfold ClassicalMaassForms.tw
    rw [hc, logNormDet_mul₃ hl, ofReal_add, mul_add, add_mul, Complex.exp_add]
    ring
  bdd := by
    obtain ⟨C, h⟩ := hf.bdd
    refine ⟨C, fun g => ?_⟩
    unfold ClassicalMaassForms.tw
    rw [norm_mul, norm_e, mul_one]
    exact h g
  cusp i hi hin μ _ D hD g := by
    have e : (fun x : Blk n i → Ad k => ClassicalMaassForms.tw t φ (uni x * g)) =
        fun x => φ (uni x * g) * exp ((t : ℂ) * lnd g * I) :=
      funext fun x => by unfold ClassicalMaassForms.tw; rw [logNormDet_mul₃ hl, logNormDet_blockUnipotent hl, zero_add]
    rw [e, MeasureTheory.integral_mul_const, hf.cusp i hi hin μ D hD g, zero_mul]
  ne := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf.ne
    exact Function.ne_iff.mpr ⟨x, mul_ne_zero hx (Complex.exp_ne_zero _)⟩

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → EisensteinSums.DetTwistSatake → IwahoriForms.TwistIsCuspForm → St_Etw := by
  intro hb _ _ hl _ hS _ k _ _ _ n u F
  have hl := hl k
  refine ⟨fun hF => hF.mul (e_cont hl u), fun g => ?_, ?_, fun hf => cusp_tw hl hf u, fun hc => ⟨fun γ g hγ => ?_, fun i hi hin g => ?_⟩,
    fun M hM y g hy => ?_, fun v a ha => ?_⟩
  · unfold ClassicalMaassForms.tw; rw [norm_mul, norm_e, mul_one]
  · funext g
    unfold ClassicalMaassForms.tw
    rw [mul_assoc, ← Complex.exp_add]
    push_cast
    rw [show (u : ℂ) * lnd g * I + -(u : ℂ) * lnd g * I = 0 by ring, Complex.exp_zero, mul_one]
  · unfold ClassicalMaassForms.tw
    rw [hc.1 γ g hγ, logNormDet_mul₃ hl]
    have := logNormDet_rational₂ (n := n) hl γ
    rw [show lnd (rat γ : G k n) = 0 from this, zero_add]
  · have e : (fun x : Blk n i → Ad k => ClassicalMaassForms.tw u F (uni x * g)) =
        fun x => F (uni x * g) * exp ((u : ℂ) * lnd g * I) :=
      funext fun x => by unfold ClassicalMaassForms.tw; rw [logNormDet_mul₃ hl, logNormDet_blockUnipotent hl, zero_add]
    have h2 := hc.2 i hi hin g
    unfold avg at h2 ⊢
    rw [e, integral_mul_const, h2, zero_mul]
  · unfold ClassicalMaassForms.tw
    rw [hM y g hy, logNormDet_mul₃ hl, GeneralLinearForms.Proofs₂.DetTwistProof.lnd_eq_zero_of_near (hb k) hl y hy, add_zero]
  · have := hS k n v F a (-(u * I)) ha
    convert this using 1
    funext g
    unfold ClassicalMaassForms.tw
    rw [mul_comm]
    congr 2
    ring

end GeneralLinearForms.Proofs₂.MaassDeterminantTwist
