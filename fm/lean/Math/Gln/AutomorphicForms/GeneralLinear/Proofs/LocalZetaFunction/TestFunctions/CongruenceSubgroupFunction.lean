import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.RightHalfPlane.ArchimedeanInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.LocalMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaTestFunctionIndicator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals
open GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (mv_vec congruenceIndicator_localMatrix mg ball_kl norm_matrix_le_iff_entries)
open GeneralLinearForms.Proofs₂.SupportCuttingStep (add_bd sub_bd)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem IK_mem_TsF [ProperSpace (v.adicCompletion k)] (t : v.adicCompletion k) (ht : t ≠ 0) : (IK v t : Mx n (v.adicCompletion k) → ℂ) ∈ TsF (v.adicCompletion k) n := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, HasCompactSupport.intro (isCompact_closedBall (of.symm 1) ‖t‖) fun x hx => ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds x (norm_pos_iff.2 ht)] with y hy
    have hyx : ∀ a b, ‖(y - x) a b‖ ≤ ‖t‖ := (norm_matrix_le_iff_entries _ _ (norm_nonneg _)).1 (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hy)
    unfold IK
    refine if_congr ?_ rfl rfl
    rw [norm_matrix_le_iff_entries _ _ (norm_nonneg _), norm_matrix_le_iff_entries _ _ (norm_nonneg _)]
    constructor
    · intro h a b
      have := sub_bd _ _ _ (h a b) (hyx a b)
      simp only [Pi.sub_apply] at this ⊢
      rwa [sub_sub_sub_cancel_left] at this
    · intro h a b
      have := add_bd _ _ _ (h a b) (hyx a b)
      simp only [Pi.sub_apply] at this ⊢
      rwa [sub_add_sub_cancel'] at this
  · unfold IK
    rw [if_neg]
    intro h
    exact hx (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact h))

theorem phase (hb : AdeleComponentProperties k) (hpsi : AdelicAnalysis.St_psi) (T : Finset (Pl k)) (a : (Ad k)ˣ) (ha : ∀ u ∉ T, ‖pv u a.val‖ = 1) (t : Ad k) (ht : IsIntegralAdele₂ t) :
    psi (∑ u ∈ T, ev u (pv u (a.val * t))) = psi (fn a.val * t) := by
  obtain ⟨p1, _, _, _, p5⟩ := hpsi k
  have e : fn a.val * t = ∑ u ∈ T, ev u (pv u (a.val * t)) + (fn a.val * t - ∑ u ∈ T, ev u (pv u (a.val * t))) := by ring
  have pvs : ∀ w, pv w (∑ u ∈ T, ev u (pv u (a.val * t))) = if w ∈ T then pv w (a.val * t) else 0 := fun w => by
    rw [map_sum]
    by_cases hw : w ∈ T
    · rw [if_pos hw, Finset.sum_eq_single w]
      · exact (hb.ev w _).2.1
      · intro u _ hu; exact (hb.ev u _).2.2 w (Ne.symm hu)
      · intro h; exact absurd hw h
    · rw [if_neg hw]
      exact Finset.sum_eq_zero fun u hu => (hb.ev u _).2.2 w (fun h => hw (h ▸ hu))
  have hI : IsIntegralAdele₂ (fn a.val * t - ∑ u ∈ T, ev u (pv u (a.val * t))) := fun w => by
    rw [map_sub, pvs, map_mul, component_finitePart_eq hb]
    by_cases hw : w ∈ T
    · rw [if_pos hw, map_mul, sub_self, norm_zero]; exact zero_le_one
    · rw [if_neg hw, sub_zero, norm_mul, ha w hw, one_mul]; exact ht w
  have hp : pinf (fn a.val * t - ∑ u ∈ T, ev u (pv u (a.val * t))) = 0 := by
    rw [map_sub, map_mul, infComponent_finitePart hb, zero_mul, map_sum, Finset.sum_eq_zero fun u _ => (hb.ev u _).1, sub_zero]
  rw [e, p1, p5 _ hI, hp]
  simp [ee]

theorem glu_IK_ThV_eq_Ph (hb : AdeleComponentProperties k) (hpsi : AdelicAnalysis.St_psi) (T : Finset (Pl k)) (M N' a : (Ad k)ˣ) (ha : ∀ u ∉ T, ‖pv u a.val‖ = 1) (hN : IsIntegralAdele₂ N'.val) (hv : ‖pv v N'.val‖ = ‖pv v M.val‖)
    (hM : ‖pv v M.val‖ < 1) (b : (Fin (n * n) → EE k) → ℝ) (y : G k n) :
    gluing₂ v (IK v (pv v M.val)) (ThV v T N' a b) (MatrixZetaIntegrals.vec y.val) = MatrixZetaIntegrals.AdelicMatrixTestFunction N' a b (MatrixZetaIntegrals.vec y.val) := by
  rw [gluing₂, mv_vec, congruenceIndicator_localMatrix hb v _ hM, MatrixZetaIntegrals.AdelicMatrixTestFunction, ThV]
  have ent : ∀ u i, pv u (MatrixZetaIntegrals.vec y.val i - MatrixZetaIntegrals.vec 1 i) = ((gv u y).val - 1) i.divNat i.modNat := fun u i => pv_sub_one_entry_eq_gv_sub_one u y _ _
  by_cases hU : ∀ i, IsIntegralAdele₂ ((N'⁻¹).val * (MatrixZetaIntegrals.vec y.val i - MatrixZetaIntegrals.vec 1 i))
  · have hU' := (integral_vec_sub_one_iff_norm_le N' y).1 hU
    have h1 : gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) := (ball_kl hb v _ hM _).1 ((norm_matrix_le_iff_entries _ _ (norm_nonneg _)).2 fun a b => hv ▸ hU' v a b)
    rw [if_pos h1, if_pos hU, if_pos (fun u _ i => by rw [ent]; exact hU' u _ _), one_mul]
    congr 2
    refine phase hb hpsi T a ha _ fun u => ?_
    rw [dot_vec, pv_trace_sub_one]
    exact sum_le _ _ _ zero_le_one fun i _ => (hU' u i i).trans (hN u)
  · rw [if_neg hU]
    by_cases h1 : gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val)
    · rw [if_pos h1, one_mul, if_neg]
      intro h2
      refine hU ((integral_vec_sub_one_iff_norm_le N' y).2 fun u a b => ?_)
      by_cases hu : u = v
      · subst hu; rw [hv]; exact h1.2 a b
      · obtain ⟨i, rfl, rfl⟩ := exists_divNat_eq_and_modNat_eq a b
        rw [← ent]; exact h2 u hu i
    · rw [if_neg h1, zero_mul]

theorem integrand_eq_indicator_congruenceUnits (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (ho : ReductionTheory.OmApi k n) (hl : IdeleLogNormProperties k) (hpsi : AdelicAnalysis.St_psi) {P T : Finset (Pl k)}
    {M N N' a : (Ad k)ˣ} {χ : (Ad k)ˣ →* ℂ} (hD : TwistingDatum T N a χ) (hS : ∀ v ∈ P, ‖pv v N'.val‖ < 1) (hI : IsIntegralAdele₂ N'.val)
    (hle : ∀ v, ‖pv v N'.val‖ ≤ ‖pv v M.val‖) (hleN : ∀ v, ‖pv v N'.val‖ ≤ ‖pv v N.val‖) {f : G k n → ℂ} (hf : Lev Set.univ M f) (b : (Fin (n * n) → EE k) → ℝ) (w : ℂ) (y : G k n) :
    (IntegralAwayFrom P).indicator (fun y => F1 N' a χ b f y * exp (w * lnd y)) y =
      (CongruenceUnits₂ N').indicator 1 y * (b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val) * f (jE (glInfiniteComponent y)) * exp (w * lnd (jE (glInfiniteComponent y)))) := by
  by_cases hy : y ∈ CongruenceUnits₂ N'
  · obtain ⟨h1, h2⟩ := (mem_congruenceUnits_iff₂ hc hS y).2 hy
    have hy' : y ∈ CongruenceUnits₂ N := fun v => ⟨(hy v).1, fun a b => ((hy v).2 a b).trans (hleN v)⟩
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem hy, Pi.one_apply, one_mul, F1, MatrixZetaIntegrals.AdelicMatrixTestFunction, if_pos h2, ← apply_eq_infComponent_of_mem_congruenceUnits hc hle hf hy,
      ← lnd_eq_lnd_jE_ginf_of_mem_UN hc ho hl hI hy]
    have e : (pinf ∘ MatrixZetaIntegrals.vec y.val : Fin (n * n) → EE k) = MatrixZetaIntegrals.vec (glInfiniteComponent y).val := rfl
    rw [e]
    linear_combination (↑(b (MatrixZetaIntegrals.vec (glInfiniteComponent y).val)) * f y * exp (w * lnd y)) * chi_psi hb hc hpsi hD hy'
  · rw [Set.indicator_of_notMem hy, zero_mul]
    by_cases h1 : y ∈ IntegralAwayFrom P
    · have h2 : ¬ ∀ i, IsIntegralAdele₂ ((N'⁻¹).val * (MatrixZetaIntegrals.vec y.val i - MatrixZetaIntegrals.vec 1 i)) := fun h2 => hy ((mem_congruenceUnits_iff₂ hc hS y).1 ⟨h1, h2⟩)
      rw [Set.indicator_of_mem h1, F1, MatrixZetaIntegrals.AdelicMatrixTestFunction, if_neg h2, zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem h1]

end GeneralLinearForms.Proofs₂.LocalZetaTestFunctionIndicator
