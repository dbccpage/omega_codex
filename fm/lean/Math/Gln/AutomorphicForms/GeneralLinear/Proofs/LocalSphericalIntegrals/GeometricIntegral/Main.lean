import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.GeometricIntegral.Summation
import Gln.AutomorphicForms.GeneralLinear.TwistsAndConjugates.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalGeometricIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem integ [ProperSpace (kv v)] (hq : 2 ≤ q v) (h1 : normalizedLocalHaarMeasure v {x | ‖x‖ ≤ 1} = 1) (hc : MeasureScalingHypothesis v) (f : kv v → ℂ) (Y : ℂ)
    (hY : ‖q v * Y‖ < 1) (hf : Continuous f) (C : ℝ) (m : ℕ)
    (hb : ∀ (y : (kv v)ˣ) (j : ℕ), m ≤ j → od y.val = -j → ‖f y.val‖ ≤ C * ‖Y‖ ^ j) : Integrable f (normalizedLocalHaarMeasure v) := by
  have hq0 : 0 < q v := by linarith
  have hq1 : 1 < q v := by linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : kv v) (q v ^ (m : ℤ))).exists_bound_of_continuousOn hf.continuousOn
  let g : kv v → ℂ := fun y => if ‖y‖ ≤ q v ^ (m : ℤ) then (M : ℂ) else ((C * ‖Y‖ ^ (-od y).toNat : ℝ) : ℂ)
  have hY' : ‖(q v : ℂ) * ((‖Y‖ : ℝ) : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, norm_norm]
    rwa [norm_mul, Complex.norm_real] at hY
  have hg := (core hq h1 hc g ((‖Y‖ : ℝ) : ℂ) hY' (M : ℂ) ((C * ‖Y‖ ^ m : ℝ) : ℂ) (m : ℤ)
    (fun y hy => if_pos hy) (fun y j hy => by
      have hn : ¬ ‖y.val‖ ≤ q v ^ (m : ℤ) := by
        rw [(hc y).2.1, zpow_le_zpow_iff_right₀ hq1]; omega
      have ht : (-od y.val).toNat = m + (j + 1) := by omega
      show (if ‖y.val‖ ≤ q v ^ (m : ℤ) then (M : ℂ) else ((C * ‖Y‖ ^ (-od y.val).toNat : ℝ) : ℂ)) = _
      rw [if_neg hn, ht]; push_cast; ring)).1
  refine hg.mono hf.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  by_cases hy : ‖y‖ ≤ q v ^ (m : ℤ)
  · show _ ≤ ‖(if ‖y‖ ≤ q v ^ (m : ℤ) then (M : ℂ) else _)‖
    rw [if_pos hy, Complex.norm_real]
    exact (hM y (mem_closedBall_zero_iff.2 hy)).trans (le_abs_self M)
  · show _ ≤ ‖(if ‖y‖ ≤ q v ^ (m : ℤ) then (M : ℂ) else _)‖
    rw [if_neg hy, Complex.norm_real]
    have hy0 : y ≠ 0 := by
      rintro rfl; exact hy (by rw [norm_zero]; exact (zpow_pos hq0 _).le)
    have e := (hc (Units.mk0 y hy0)).2.1
    rw [Units.val_mk0] at e
    rw [e, zpow_le_zpow_iff_right₀ hq1] at hy
    have := hb (Units.mk0 y hy0) (-od y).toNat (by omega) (by rw [Units.val_mk0]; omega)
    rw [Units.val_mk0] at this
    exact this.trans (le_abs_self _)

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → LocalHaarMeasureProperties → St_geo := by
  intro hq hm k _ _ v f Y hY
  obtain ⟨hP, -, h1, hc, -⟩ := hm k v
  have hq2 := (hq k).1 v
  have hc' : MeasureScalingHypothesis v := fun c => ⟨(hc c).1, (hc c).2.1, (hc c).2.2.2.1, (hc c).2.2.2.2⟩
  refine ⟨fun A B m hA hB => (core hq2 h1 hc' f Y hY A B m hA hB).2, ?_⟩
  rintro hf ⟨C, m, hb⟩
  exact integ hq2 h1 hc' f Y hY hf C m hb

end GeneralLinearForms.Proofs₂.SphericalGeometricIntegral
