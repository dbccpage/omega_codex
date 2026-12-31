import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BumpFunctions.FrobeniusDistance

open Matrix Topology Filter MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConjugationInvariantBump
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem ball_mem {n : ℕ} {η : ℝ} (hη : 0 ≤ η) (x : Fin n → Fin n → ℝ) :
    x ∈ Metric.closedBall (of.symm (1 : Matrix (Fin n) (Fin n) ℝ)) η ↔
      ∀ a b, |x a b - (1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ η := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hη]
  refine forall_congr' fun a => ?_
  rw [dist_pi_le_iff hη]
  refine forall_congr' fun b => ?_
  rw [Real.dist_eq]
  simp

theorem main : GeneralLinearForms.GodementJacquet.ExistsBumpNearIdentityMatrix := by
  intro n δ hδ
  obtain ⟨ε, hε, hu⟩ := unit_ball n
  set η := min δ (ε / 2) with hη
  have hη0 : 0 < η := lt_min hδ (half_pos hε)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηε : η < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  set y0 := of.symm (1 : Matrix (Fin n) (Fin n) ℝ) with hy0
  let b : (Fin n → Fin n → ℝ) → ℝ := fun x => expNegInvGlue (η ^ 2 - qd x)
  have bc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_qd)
  have bnn : ∀ x, 0 ≤ b x := fun x => expNegInvGlue.nonneg _
  have bsupp : ∀ x, b x ≠ 0 → ∀ a c, |x a c - (1 : Matrix (Fin n) (Fin n) ℝ) a c| < η := by
    intro x hx a c
    have hq : qd x < η ^ 2 := by
      by_contra h
      exact hx (expNegInvGlue.zero_of_nonpos (by linarith [not_lt.mp h]))
    have h2 := sq_entry_sub_one_le_frobeniusDistSq x a c
    have h3 := sq_abs (x a c - (1 : Matrix (Fin n) (Fin n) ℝ) a c)
    nlinarith [abs_nonneg (x a c - (1 : Matrix (Fin n) (Fin n) ℝ) a c)]
  have tsub : ∀ f : (Fin n → Fin n → ℝ) → ℂ, (∀ x, f x ≠ 0 → b x ≠ 0) →
      tsupport f ⊆ Metric.closedBall y0 η := by
    intro f hf
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    exact (ball_mem hη0.le x).2 fun a c => (bsupp x (hf x hx) a c).le
  have btsub : tsupport b ⊆ Metric.closedBall y0 η :=
    closure_minimal (fun x hx => (ball_mem hη0.le x).2 fun a c => (bsupp x hx a c).le) Metric.isClosed_closedBall
  have baseChangeStatement₂ : HasCompactSupport b := (isCompact_closedBall y0 η).of_isClosed_subset (isClosed_tsupport _) btsub
  have hm : muM volume n n = (volume : Measure (Fin n → Fin n → ℝ)) := rfl
  have b1 : b y0 ≠ 0 := by
    have : qd y0 = 0 := by simp [qd, hy0]
    simp only [b, this, sub_zero]
    exact (expNegInvGlue.pos_of_pos (pow_pos hη0 2)).ne'
  have hI : 0 < ∫ x, b x ∂muM volume n n := by
    rw [hm]
    exact bc.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero baseChangeStatement₂ bnn b1
  set I := ∫ x, b x ∂muM volume n n with hIdef
  refine ⟨fun x => I⁻¹ * b x, ⟨?_, ?_, ?_⟩, contDiff_const.mul bc, fun x => mul_nonneg (inv_nonneg.2 hI.le) (bnn x),
    ?_, ?_, ?_⟩
  · exact Complex.continuous_ofReal.comp (continuous_const.mul bc.continuous)
  · refine (isCompact_closedBall y0 η).of_isClosed_subset (isClosed_tsupport _) (tsub _ fun x hx h0 => hx ?_)
    simp [h0]
  · refine (tsub _ fun x hx h0 => hx ?_).trans fun x hx => hu x fun a c => ?_
    · simp [h0]
    · exact lt_of_le_of_lt ((ball_mem hη0.le x).1 hx a c) hηε
  · rw [integral_const_mul, inv_mul_cancel₀ hI.ne']
  · intro x hx a c
    have h0 : b x ≠ 0 := fun h => hx (by simp [h])
    simp only [Matrix.sub_apply, of_apply]
    exact (bsupp x h0 a c).le.trans hηδ
  · intro o ho x
    simp only [b, qd_orthogonal_conj o ho x]

end GeneralLinearForms.GodementJacquet.ConjugationInvariantBump
