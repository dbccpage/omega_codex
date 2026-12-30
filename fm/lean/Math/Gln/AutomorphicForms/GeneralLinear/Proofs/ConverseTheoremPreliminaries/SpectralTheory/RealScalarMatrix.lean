import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.ScalarMatrices
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.DeterminantMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CentralAverage
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def z (k : Type) [Field k] [NumberField k] (m : ℕ) (s : ℝ) : G k m := blockScalarDiagonal m (zr k s)

theorem zr0 (hl : IdeleLogNormProperties k) : zr k 0 = 1 := by
  have h := hl.zr'.2 0 0
  rw [add_zero] at h
  exact mul_left_cancel (a := zr k 0) (h.symm.trans (mul_one _).symm)

theorem z_add (hl : IdeleLogNormProperties k) (s t : ℝ) : z k m (s + t) = z k m s * z k m t := by
  unfold z; rw [hl.zr'.2, GeneralLinearForms.Proofs₂.TwistCentralCharacter.partialScalar_mul₆]

theorem z_zero (hl : IdeleLogNormProperties k) : z k m 0 = 1 := by
  unfold z; rw [zr0 hl, GeneralLinearForms.Proofs₂.TwistCentralCharacter.dia_one_eq_one]

theorem z_comm (s : ℝ) (g : G k m) : z k m s * g = g * z k m s := GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃ _ g

theorem logNorm_one₂ (hl : IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have := hl.mul 1 1
  rw [mul_one] at this; linarith

theorem logNorm_pow₂ (hl : IdeleLogNormProperties k) (c : (Ad k)ˣ) (n : ℕ) : ln (c ^ n) = n * ln c := by
  induction n with
  | zero => simp [logNorm_one₂ hl]
  | succ n ih => rw [pow_succ, hl.mul, ih]; push_cast; ring

theorem logDet_central_mul (hl : IdeleLogNormProperties k) (ho : OmApi k m) (s : ℝ) (g : G k m) : lnd (z k m s * g) = m * s + lnd g := by
  rw [ho.lnd.2.1]
  congr 1
  have e : GeneralLinearGroup.det (z k m s) = zr k s ^ m := by
    ext
    rw [GeneralLinearGroup.val_det_apply, z, GeneralLinearForms.Proofs₂.TwistCentralCharacter.coe_dia_eq_diagonal_const, det_diagonal]
    simp
  unfold lnd
  rw [e, logNorm_pow₂ hl, (hl.zr s).1]

theorem logNormDet_unipotent_mul₂ (hl : IdeleLogNormProperties k) (ho : OmApi k m) {i : ℕ} (x : Blk m i → Ad k) (g : G k m) : lnd (uni x * g) = lnd g := by
  rw [ho.lnd.2.1]
  unfold lnd
  rw [GeneralLinearForms.Proofs₂.TwistsOfForms.det_uni, logNorm_one₂ hl, zero_add]

theorem logNormDet_rat_mul (ho : OmApi k m) (γ : GL (Fin m) k) (g : G k m) : lnd (rat γ * g) = lnd g := by
  rw [ho.lnd.2.1, ho.lnd.2.2, zero_add]

theorem z_cont (hc : St_cont) (hm : MatApi (Ad k) m) (hl : IdeleLogNormProperties k) : Continuous (z k m) := by
  have e : z k m = fun s => dg fun _ : Fin m => zr k s := by
    funext s
    rw [z, (hm.dg).2.2.1]
    congr 1; funext j; simp [j.isLt]
  rw [e]
  exact (hc k m 0).2.2.1.comp (continuous_pi fun _ => hl.zr'.1)

def E (m : ℕ) (D : G k m → ℂ) (g : G k m) (t : ℝ) : ℂ := D (z k m ((t - lnd g) / m) * g)

theorem logDet_central_normalise (hl : IdeleLogNormProperties k) (ho : OmApi k m) (hm0 : 0 < m) (g : G k m) (t : ℝ) : lnd (z k m ((t - lnd g) / m) * g) = t := by
  rw [logDet_central_mul hl ho]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  field_simp; ring

theorem apply_realScalar_mul (hl : IdeleLogNormProperties k) (ho : OmApi k m) (hm0 : 0 < m) (D : G k m → ℂ) (x : ℝ) (g : G k m) (t : ℝ) :
    E m D (z k m x * g) t = E m D g t := by
  unfold E
  rw [logDet_central_mul hl ho, ← mul_assoc, ← z_add hl]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  congr 3
  field_simp; ring

theorem E_left (D : G k m → ℂ) (y g : G k m) (t : ℝ) (hy : lnd (y * g) = lnd g) :
    E m D (y * g) t = D (y * (z k m ((t - lnd g) / m) * g)) := by
  unfold E
  rw [hy, ← mul_assoc, ← mul_assoc, z_comm]

theorem E_cont (hc : St_cont) (hm : MatApi (Ad k) m) (hl : IdeleLogNormProperties k) (ho : OmApi k m) {D : G k m → ℂ} (hD : Continuous D) :
    Continuous (Function.uncurry (E m D)) := by
  unfold E
  refine hD.comp (((z_cont hc hm hl).comp ?_).mul continuous_fst)
  exact (continuous_snd.sub (ho.lnd.1.comp continuous_fst)).div_const _

end GeneralLinearForms.Proofs₂.CentralAverage
