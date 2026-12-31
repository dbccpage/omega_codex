import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.GenusZeroDeterminant.FoxMatrixStatement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.MarkingAndFoxMatrix
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroDeterminant Matrix Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isLocallyConstant_toZModPow₁₀ (n : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(n : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  filter_upwards [Metric.closedBall_mem_nhds x hp] with y hy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    ← dist_eq_norm]
  exact hy

theorem exists_norm_ev_le_pow_of_mem_mm_pow (hE : GroupRingEvaluationRules p) {h n : ℕ} {ξ : Fin h → ℂ_[p]} (hn : ∀ i, ξ i ^ p ^ n = 1) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ k, ∀ f ∈ padicSeriesMaximalIdeal p h ^ k, ‖ev p ξ f‖ ≤ ρ ^ k := by
  obtain ⟨⟨E, hE1, hEC, -⟩, -, -, hlt, -⟩ := (hE h).2.2 n ξ hn
  have hio : ∀ a : ℤ_[p], ‖padicIntToComplexPadic p a‖ = ‖a‖ := fun a => by
    change ‖algebraMap ℚ_[p] ℂ_[p] a‖ = _
    rw [norm_algebraMap']; rfl
  have h1 : ∀ f, ‖E f‖ ≤ 1 := fun f => by
    rw [hE1, ← sub_add_cancel (ev p ξ f) (padicIntToComplexPadic p (MvPowerSeries.constantCoeff f))]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hlt f).le (by rw [hio]; exact PadicInt.norm_le_one _))
  let g : Option (Fin h) → padicIntMvPowerSeries p h := fun o => o.elim (MvPowerSeries.C (p : ℤ_[p])) MvPowerSeries.X
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖E (g o)‖) ⟨none, Finset.mem_univ _⟩
  have h2 : ∀ f ∈ padicSeriesMaximalIdeal p h, ‖E f‖ ≤ ‖E (g o)‖ := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      exacts [ho none (Finset.mem_univ _), ho (some i) (Finset.mem_univ _)]
    | zero => simp
    | add x y _ _ a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | smul a x _ b => rw [smul_eq_mul, map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h1 a)).trans b
  refine ⟨‖E (g o)‖, norm_nonneg _, ?_, fun k => ?_⟩
  · rcases o with _ | i
    · change ‖E (MvPowerSeries.C _)‖ < 1
      rw [hEC, hio]; exact PadicInt.norm_lt_one_iff_dvd _ |>.2 dvd_rfl
    · have := hlt (MvPowerSeries.X i)
      rw [MvPowerSeries.constantCoeff_X,
        show padicIntToComplexPadic p 0 = 0 from norm_eq_zero.1 (by rw [hio, norm_zero]), sub_zero, ← hE1] at this
      exact this
  simp only [← hE1]
  induction k with
  | zero => intro f _; simpa using h1 f
  | succ k ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [map_mul, norm_mul, pow_succ]; exact mul_le_mul (ih a ha) (h2 b hb) (norm_nonneg _) (by positivity)
    · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem moduleMatrixEqPushedFox_holds : ModuleMatrixEqPushedFox p := by
  intro _ hG X M act U _ hP hF H1 h1 ρ1 hρ b' hb' _ a UA hFox σ hσ1 hσ
  refine Matrix.ext fun r j => ?_
  rw [← sub_eq_zero]
  refine (hG.ev M.h).2.1 X.hyp.1.1 _ fun ξ ⟨n, hn⟩ => ?_
  obtain ⟨⟨E, hE, -, -⟩, hgrp, hpush, -⟩ := (hG.ev M.h).2.2 n ξ hn
  obtain ⟨ρ, r0, r1, hρk⟩ := exists_norm_ev_le_pow_of_mem_mm_pow hG.ev hn
  have hab : ∀ v w : (⊤ : Subgroup M.V), M.ab ((v * w : (⊤ : Subgroup M.V)) : M.V) =
      M.ab (v : M.V) + M.ab (w : M.V) := fun v w => funext fun i => (hP.2.2.1 i).2 _ v.1.2 _ w.1.2
  have hpow : ∀ z, E (grp p z) ^ p ^ n = 1 := fun z => by
    rw [hE, hgrp, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ => by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]
  have hne : ∀ z, E (grp p z) ≠ 0 := fun z h => by
    have := hpow z
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at this
    exact zero_ne_one this
  let ψ : (⊤ : Subgroup M.V) →* ℂ_[p]ˣ := MonoidHom.mk' (fun v => Units.mk0 _ (hne (M.ab (v : M.V)))) fun v w =>
    Units.ext (by simp only [Units.val_mul, Units.val_mk0]; rw [hab, (hG.gr M.h).2.1, map_mul])
  have hc : Continuous fun v : (⊤ : Subgroup M.V) => ((v : M.V) : X.F) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hψ : IsPPowerOrderChar p ⊤ ψ := by
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_, n, fun v => Units.ext (by simpa [ψ] using hpow _)⟩
    filter_upwards [eventually_all.2 fun i => ((isLocallyConstant_toZModPow₁₀ n).comp_continuous
      ((hP.2.2.1 i).1.comp_continuous hc fun v => v.1.2)).eventually_eq v] with w hw
    refine Units.ext ?_
    change E (grp p _) = E (grp p _)
    rw [hE, hE, hgrp, hgrp]
    exact Finset.prod_congr rfl fun i _ => congrArg (fun t : ZMod (p ^ n) => ξ i ^ t.val) (hw i)
  have hφ : (fun v : (⊤ : Subgroup M.V) => E (M.D (v : M.V) r)) ∈ crossedHomSubmodule p ⊤ ψ := by
    refine ⟨Metric.continuous_iff'.2 fun v ε hε => ?_, fun v w => ?_⟩
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε r1
      filter_upwards [((hF.2.2.2.1 k r).comp_continuous (continuous_subtype_val (p := (· ∈ (⊤ : Subgroup M.V))))).eventually_eq v]
        with w hw
      rw [dist_eq_norm, ← map_sub, hE]
      exact (hρk k _ (Ideal.Quotient.eq.1 hw)).trans_lt hk
    · have := congrFun (hF.1 _ v.1.2 _ w.1.2) r
      change E (M.D (((v : M.V) : X.F) * (w : M.V)) r) = _
      rw [this, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
      rfl
  have h3 := hFox.2.2 ⟨σ, hσ1⟩ ψ hψ _ hφ j
  have hD : ∀ i, M.D (M.b i) = Pi.single i 1 := fun i => hF.2.1 i
  obtain ⟨Rm, hR⟩ := (hG.pu.2 M.h M.h (openActionMatrixEntry p act σ)).1
  have h4 : M.D (ρ1 ⟨σ, hσ1⟩ (b' j : M.V) : M.V) r = U σ r j := by
    rw [hρ, hb', hF.2.2.2.2 ⟨σ, h1 hσ1⟩ hσ _ (M.b j).2, hD]
    change ∑ s, U σ r s * push p (openActionMatrixEntry p act σ) ((Pi.single j 1 : Fin M.R → padicIntMvPowerSeries p M.h) s) = _
    rw [Finset.sum_eq_single j (fun s _ hs => by rw [Pi.single_eq_of_ne hs, ← hR, map_zero, mul_zero]) (by simp),
      Pi.single_eq_same, ← hR, map_one, mul_one]
  simp only [h4, hb', hD] at h3
  rw [Finset.sum_eq_single r (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, map_zero, zero_mul]) (by simp),
    Pi.single_eq_same, map_one, one_mul] at h3
  rw [← hE, map_sub, h3, Matrix.map_apply, hE, sub_eq_zero]
  refine Eq.trans ?_ (hpush M.R (fun r => M.ab (M.b r : X.F)) _).symm
  congr 1
  funext k
  change E (grp p (M.ab _)) = _
  rw [hb', hE]
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.MarkingAndFoxMatrix
