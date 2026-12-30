import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuadraticCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Ideles.CircleHomomorphisms

open Filter Complex Matrix MeasureTheory NumberField RamanujanSelberg
open scoped Classical ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticRealCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem ch_real_eq_sign_mul_exp (x : CharacterEntry) (t : ℝˣ) : ch x t = (if 0 < t.val then 1 else (-1) ^ x.1) * exp (x.2 * Real.log t.val) := by
  have hd : dd ℝ = 1 := Module.finrank_self ℝ
  unfold ArchimedeanWhittaker.ch cc md
  rw [hd, pow_one, Real.norm_eq_abs, Real.log_abs]
  congr 1
  rcases lt_or_gt_of_ne t.ne_zero with h | h
  · rw [if_neg (not_lt.2 h.le), abs_of_neg h]
    congr 1
    have : (t.val : ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
    simp only [RCLike.re_to_real, RCLike.im_to_real, ofReal_zero, zero_mul, add_zero, ofReal_neg]
    field_simp
  · rw [if_pos h, abs_of_pos h]
    have : (t.val : ℂ) ≠ 0 := by exact_mod_cast t.ne_zero
    simp only [RCLike.re_to_real, RCLike.im_to_real, ofReal_zero, zero_mul, add_zero]
    rw [div_self this, _root_.one_zpow]

def ex (s : ℝ) : ℝˣ := Units.mk0 (Real.exp s) (Real.exp_ne_zero s)

theorem classify (c : ℝˣ → ℂ) (hc : Continuous c) (hm : ∀ a b, c (a * b) = c a * c b) (h1 : ∀ a, ‖c a‖ = 1) :
    ∃ x : CharacterEntry, (x.1 = 0 ∨ x.1 = 1) ∧ x.2.re = 0 ∧ ∀ t, c t = ch x t := by
  have hex : Continuous ex := Units.isEmbedding_val₀.continuous_iff.2 Real.continuous_exp
  obtain ⟨u, hu⟩ := GeneralLinearForms.Proofs₂.IdeleCharacters.circ_hom (fun s => c (ex s)) (hc.comp hex) (fun a b => by
    rw [← hm]; congr 1; exact Units.ext (Real.exp_add a b)) (fun s => h1 _)
  have hne : ∀ a, c a ≠ 0 := fun a h => by simpa [h] using h1 a
  have c1 : c 1 = 1 := by
    have := hm 1 1
    rw [mul_one] at this
    exact (mul_eq_left₀ (hne 1)).1 this.symm
  have cm : c (-1) = 1 ∨ c (-1) = -1 := by
    have := hm (-1) (-1)
    rw [neg_mul_neg, mul_one, c1] at this
    exact mul_self_eq_one_iff.1 this.symm
  have key : ∀ (ε : ℤ), c (-1) = (-1) ^ ε → ∀ t, c t = ch (ε, -(u : ℂ) * I) t := by
    intro ε hε t
    rw [ch_real_eq_sign_mul_exp]
    have e0 : exp ((ε, -(u : ℂ) * I).2 * Real.log t.val) = c (ex (Real.log t.val)) := by
      rw [hu]; congr 1; simp only; ring
    rw [e0]
    rcases lt_or_gt_of_ne t.ne_zero with h | h
    · rw [if_neg (not_lt.2 h.le), ← hε, ← hm]
      congr 1
      refine Units.ext ?_
      simp only [ex, Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]
      rw [← Real.log_neg_eq_log, Real.exp_log (by linarith)]; ring
    · rw [if_pos h, one_mul]
      congr 1
      exact Units.ext (Real.exp_log h).symm
  rcases cm with h | h
  · exact ⟨(0, -(u : ℂ) * I), Or.inl rfl, by simp, key 0 (by simpa using h)⟩
  · exact ⟨(1, -(u : ℂ) * I), Or.inr rfl, by simp, key 1 (by simpa using h)⟩

def RealCharacterFormula (x : CharacterEntry) (a : ℝ) : ℂ := (if 0 < a then 1 else (-1) ^ x.1) * exp (x.2 * Real.log a)

theorem contDiffAt_realCharacterFormula (x : CharacterEntry) {a : ℝ} (ha : a ≠ 0) : ContDiffAt ℝ ∞ (RealCharacterFormula x) a := by
  unfold RealCharacterFormula
  refine ContDiffAt.mul ?_ ?_
  · have : (fun b : ℝ => if 0 < b then (1 : ℂ) else (-1) ^ x.1) =ᶠ[𝓝 a] fun _ => if 0 < a then (1 : ℂ) else (-1) ^ x.1 := by
      rcases lt_or_gt_of_ne ha with h | h
      · filter_upwards [Iio_mem_nhds h] with b hb
        rw [if_neg (not_lt.2 (le_of_lt (show b < 0 from hb))), if_neg (not_lt.2 h.le)]
      · filter_upwards [Ioi_mem_nhds h] with b hb
        rw [if_pos (show 0 < b from hb), if_pos h]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact Complex.contDiff_exp.contDiffAt.comp a (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp a ((Real.contDiffAt_log).2 ha)))

end GeneralLinearForms.Proofs₂.QuadraticRealCharacter
