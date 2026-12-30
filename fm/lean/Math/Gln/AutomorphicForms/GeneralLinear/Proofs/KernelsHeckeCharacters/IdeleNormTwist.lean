import Gln.AutomorphicForms.GeneralLinear.Proofs.KernelsHeckeCharacters.IdeleComponents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleNormTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.KernelsHeckeCharacters
open GeneralLinearForms.Proofs₂.IsobaricIdeleOrder (ord cp ord_mul)
open GeneralLinearForms.Proofs₂.CharacterExtension₂
open GeneralLinearForms.Proofs₂.CuspFormsOnGL1 (localCharacter_mul₅ cu_zpow_eq_zpow val_one)

variable {k : Type} [Field k] [NumberField k]

theorem ideleLogNorm_one₃ (L : IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have := L.mul 1 1
  rw [mul_one] at this
  linarith

def tw (L : IdeleLogNormProperties k) (τ : ℝ) : (Ad k)ˣ →* ℂ where
  toFun a := exp (((τ * ln a : ℝ) : ℂ) * I)
  map_one' := by rw [ideleLogNorm_one₃ L]; simp
  map_mul' a b := by rw [L.mul, ← Complex.exp_add]; congr 1; push_cast; ring

theorem tw_char (L : IdeleLogNormProperties k) (τ : ℝ) : IsChar (tw L τ) := by
  refine ⟨?_, fun z => Complex.norm_exp_ofReal_mul_I _, fun x => ?_⟩
  · show Continuous fun a : (Ad k)ˣ => exp (((τ * ln a : ℝ) : ℂ) * I)
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul L.cont)).mul continuous_const)
  · show exp (((τ * ln _ : ℝ) : ℂ) * I) = 1
    rw [L.rat]; simp

theorem logNorm_localIdele (L : IdeleLogNormProperties k) (v : Pl k) (x : (v.adicCompletion k)ˣ) : ln (D v x) = Real.log ‖x.val‖ := by
  rw [L.fin (D v x) {v} (pinf_D_eq_one v x) (fun w hw => by
    have : pv w ((D v x : (Ad k)ˣ) : Ad k) = 1 := cp_D_eq_one_of_ne v w x (fun h => hw (by rw [h]; exact Finset.mem_singleton_self v))
    rw [this, norm_one]), Finset.sum_singleton]
  have : pv v ((D v x : (Ad k)ˣ) : Ad k) = x.val := component_localIdele v x
  rw [this]

theorem localComponent_normTwist (L : IdeleLogNormProperties k) (τ : ℝ) (v : Pl k) (x : (v.adicCompletion k)ˣ) :
    cu (tw L τ) v x = exp (((τ * Real.log ‖x.val‖ : ℝ) : ℂ) * I) := by
  show exp (((τ * ln (D v x) : ℝ) : ℂ) * I) = _
  rw [logNorm_localIdele L]

end GeneralLinearForms.Proofs₂.IdeleNormTwist
