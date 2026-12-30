import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Lemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.OrderOfZero.Vanishing
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.IntegrableMajorant

open Filter Complex RamanujanSelberg Matrix MeasureTheory Metric
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergBaseVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.OrderOfZeroVanishing

theorem main : St_van → AuxiliaryWhittakerModerateGrowth → KernelIntegralInStrip := by
  intro _ hbV 𝕜 _ _ _ μ hμ N r hr ν hν T e W W' σ E hF hW y₀ κ q a b C hκ hi hE s₂ h1 h2
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨_, _, _, hyc, ⟨C₀, hC₀, hyb⟩, _⟩ := hbV 𝕜 N r (Nat.lt_succ_iff.1 hr) W y₀ hW
  let w : Mx (N + 1) 𝕜 → ℂ := fun X => ex0 κ X / md (of X).det ^ (N + 1)
  let K : Mx (N + 1) 𝕜 → ℂ → ℂ := fun X s => ex0 (fun g => E (yg r y₀ g) 1 s) X
  let gb : Mx (N + 1) 𝕜 → ℝ := fun X => ‖ex0 (fun g => ((C * C₀ ^ q * bn g ^ q : ℝ) : ℂ)) X‖
  have hdet : Measurable fun X : Mx (N + 1) 𝕜 => ((md (of X).det ^ (N + 1) : ℝ) : ℂ) := by
    have c1 : Continuous fun X : Mx (N + 1) 𝕜 => (of X).det := (continuous_id.matrix_det : Continuous fun y : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 => y.det)
    have c2 : Continuous fun X : Mx (N + 1) 𝕜 => md (of X).det ^ (N + 1) := by unfold md; exact ((continuous_norm.comp c1).pow _).pow _
    exact (Complex.continuous_ofReal.comp c2).measurable
  have hw : Measurable w := by
    have h9 := (GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange.measurable_extendByZero hκ).div hdet
    have e9 : w = (ex0 κ / fun X : Mx (N + 1) 𝕜 => ((md (of X).det ^ (N + 1) : ℝ) : ℂ)) := by
      funext X; show ex0 κ X / md (of X).det ^ (N + 1) = ex0 κ X / ((md (of X).det ^ (N + 1) : ℝ) : ℂ); push_cast; rfl
    rw [e9]; exact h9
  have cE : Continuous fun p : ℂ × GL (Fin (N + 1)) 𝕜 => E (yg r y₀ p.2) 1 p.1 :=
    hF.cont.comp ((hyc.comp continuous_snd).prodMk (continuous_const.prodMk continuous_fst))
  have hv : IsDominatedKernelFamily (muM μ (N + 1) (N + 1)) w s₂ 1 K gb := by
    refine ⟨one_pos, fun X => ?_, ?_, fun X s hs => ?_, ?_⟩
    · show Differentiable ℂ fun s => ex0 (fun g => E (yg r y₀ g) 1 s) X
      unfold ex0
      split_ifs
      · exact (hF.bs _ _).1
      · exact differentiable_const _
    · have := GeneralLinearForms.Proofs₂.L_j35.measurable_extendByZero_prod (X := ℂ) (fun p : ℂ × GL (Fin (N + 1)) 𝕜 => E (yg r y₀ p.2) 1 p.1) cE
      exact this.comp (measurable_snd.prodMk measurable_fst)
    · show ‖ex0 (fun g => E (yg r y₀ g) 1 s) X‖ ≤ ‖ex0 (fun g => ((C * C₀ ^ q * bn g ^ q : ℝ) : ℂ)) X‖
      unfold ex0
      split_ifs with hu
      · have r1 := Complex.abs_re_le_norm (s - s₂)
        rw [Complex.sub_re] at r1
        have r2 := abs_le.1 (le_trans r1 hs)
        have hb1 : 1 ≤ bn hu.unit := by
          unfold bn
          have : 0 ≤ ∑ a, ∑ b, (‖hu.unit.val a b‖ + ‖hu.unit.inv a b‖) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
          linarith
        have := hE (yg r y₀ hu.unit) s (C₀ * bn hu.unit) (one_le_mul_of_one_le_of_one_le hC₀ hb1) (hyb _) (by linarith [r2.1]) (by linarith [r2.2])
        rw [Complex.norm_real, Real.norm_eq_abs]
        refine le_trans this (le_trans (le_of_eq ?_) (le_abs_self _))
        rw [mul_pow]; ring
      · simp
    · have e1 : (fun X => ‖w X‖ * gb X) = fun X => |C * C₀ ^ q| * ‖ex0 (fun x => κ x * (bn x ^ q : ℝ)) X / md (of X).det ^ (N + 1)‖ := by
        funext X
        show ‖ex0 κ X / md (of X).det ^ (N + 1)‖ * ‖ex0 (fun g => ((C * C₀ ^ q * bn g ^ q : ℝ) : ℂ)) X‖ = _
        unfold ex0
        split_ifs with hu
        · rw [norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          ring
        · simp
      rw [e1]
      exact (hi.norm).const_mul _
  have hfun : (fun s => GeneralLinearIntegral μ fun g => κ g * E (yg r y₀ g) 1 s) = fun s => ∫ X, w X * K X s ∂muM μ (N + 1) (N + 1) := by
    funext s
    unfold GeneralLinearIntegral
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    show ex0 (fun g => κ g * E (yg r y₀ g) 1 s) X / md (of X).det ^ (N + 1) = ex0 κ X / md (of X).det ^ (N + 1) * ex0 (fun g => E (yg r y₀ g) 1 s) X
    unfold ex0
    split_ifs
    · ring
    · simp
  rw [hfun]
  have : DifferentiableOn ℂ (fun s => ∫ X, w X * K X s ∂muM μ (N + 1) (N + 1)) (ball s₂ (1 / 2)) := fun s hs =>
    (hd hw hv s hs).differentiableAt.differentiableWithinAt
  exact this.analyticAt (ball_mem_nhds _ (by norm_num))

end GeneralLinearForms.Proofs₂.RankinSelbergBaseVanishing
