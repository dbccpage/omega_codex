import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.DiagonalContinuation
import Gln.ArtinConjecture.GaloisFields.LFunctions.SpectralDensity.WeightSize
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Complex Filter Set NumberField
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s4
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K} (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

theorem continuous_inv_pairFactor_imaginaryAxis {B : Base} (W : TowerWithFamilies B) (ρ ρ' : B.Form) (hDE : IsEntireRankinSelbergExtension W ρ ρ' (DEz W ρ ρ'))
    (hnz : ∀ s : ℝ, DEz W ρ ρ' (s * I) ≠ 0) : Continuous fun s : ℝ => (ContinuedRankinSelbergFunction W ρ ρ' (s * I))⁻¹ := by
  have e : (fun s : ℝ => (ContinuedRankinSelbergFunction W ρ ρ' (s * I))⁻¹) = fun s : ℝ => ee ρ ρ' ((s : ℂ) * I) / DEz W ρ ρ' ((s : ℂ) * I) := by
    funext s; rw [DE_eq_DEz_div_ee, inv_div]
  rw [e]
  refine Continuous.div ?_ (hDE.1.continuous.comp (by fun_prop)) hnz
  unfold ee; split
  · fun_prop
  · exact continuous_const

theorem norm_inv_pairFactor_imaginaryAxis_le {B : Base} (W : TowerWithFamilies B) {c : Consts} (h4 : W.A4 c) (ρ ρ' : B.Form) (hr : B.rank ρ ≤ c.R)
    (hr' : B.rank ρ' ≤ c.R) (hDE : IsEntireRankinSelbergExtension W ρ ρ' (DEz W ρ ρ')) (Kb : ℝ) (hKb : 0 < Kb)
    (hbr : ∀ s : ℝ, Kb * (B.cond ρ * B.cond ρ' * (1 + |s|)) ^ (-c.C) ≤ ‖W.DD ρ ρ' (s * I)‖) (s : ℝ) :
    ‖(ContinuedRankinSelbergFunction W ρ ρ' (s * I))⁻¹‖ ≤ Kb⁻¹ * (B.cond ρ * B.cond ρ' * (1 + |s|)) ^ c.C := by
  have hb := hbr s
  have hc1 := (h4.rank ρ).2
  have hc2 := (h4.rank ρ').2
  have hX : 0 < B.cond ρ * B.cond ρ' * (1 + |s|) := mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have hlb0 : 0 < Kb * (B.cond ρ * B.cond ρ' * (1 + |s|)) ^ (-c.C) := mul_pos hKb (Real.rpow_pos_of_pos hX _)
  rw [DE_eq_DEz_div_ee, entireRankinSelberg_eq_ite_mul_pairFactor W h4 hr hr' hDE (by simp; exact ArtinGaloisProofs.A6Symm.theta_pos c), inv_div, norm_div, norm_mul]
  have hDD : 0 < ‖W.DD ρ ρ' (s * I)‖ := lt_of_lt_of_le hlb0 hb
  have hfac : ‖ee ρ ρ' ((s : ℂ) * I)‖ ≤ ‖(if ρ = ρ' then (s : ℂ) * I + 1 else 1 : ℂ)‖ := by
    unfold ee; split
    · have e1 : ‖(s : ℂ) * I‖ = |s| := by simp
      have e2 : ‖(s : ℂ) * I + 1‖ = Real.sqrt (s ^ 2 + 1) := by
        rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; ring
      rw [e1, e2]; exact Real.abs_le_sqrt (by nlinarith [sq_abs s])
    · simp
  have hfac0 : 0 < ‖(if ρ = ρ' then (s : ℂ) * I + 1 else 1 : ℂ)‖ := by
    split
    · rw [norm_pos_iff]; intro h0; have := congrArg Complex.re h0; simp at this
    · simp
  rw [div_le_iff₀ (mul_pos hfac0 hDD)]
  have e : Kb⁻¹ * (B.cond ρ * B.cond ρ' * (1 + |s|)) ^ c.C * (‖(if ρ = ρ' then (s : ℂ) * I + 1 else 1 : ℂ)‖ * ‖W.DD ρ ρ' (s * I)‖)
      ≥ Kb⁻¹ * (B.cond ρ * B.cond ρ' * (1 + |s|)) ^ c.C * (‖(if ρ = ρ' then (s : ℂ) * I + 1 else 1 : ℂ)‖ *
        (Kb * (B.cond ρ * B.cond ρ' * (1 + |s|)) ^ (-c.C))) := by
    gcongr
  have e2 : Kb⁻¹ * (B.cond ρ * B.cond ρ' * (1 + |s|)) ^ c.C * (‖(if ρ = ρ' then (s : ℂ) * I + 1 else 1 : ℂ)‖ *
        (Kb * (B.cond ρ * B.cond ρ' * (1 + |s|)) ^ (-c.C))) = ‖(if ρ = ρ' then (s : ℂ) * I + 1 else 1 : ℂ)‖ := by
    rw [Real.rpow_neg hX.le]
    field_simp
  linarith

end ArtinGaloisProofs.a12_s4
