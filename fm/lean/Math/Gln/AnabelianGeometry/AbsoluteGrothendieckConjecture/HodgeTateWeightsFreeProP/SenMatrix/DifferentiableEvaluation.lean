import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.EvaluationLinear
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.DerivativeComparison

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem norm_div_sharpRootEpsilonSubOne_le_one (hp3 : 3 ≤ p) {h : ℕ} (n : ℕ) (z : Fin h → ℂ_[p]) (hz : isLevelTorsionPoint p n z) :
    ∀ k, ‖z k / sharpRootEpsilonSubOne p (by omega) n‖ ≤ 1 := by
  intro k
  rw [norm_div, sharpRootEpsilonSubOne_norm p hp3 n]
  have hpos : 0 < torsionPointRadius p n := by
    unfold torsionPointRadius
    exact Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  rw [div_le_one hpos]
  exact torsion_norm_le_levelRadius_of_one_add_pow_eq_one p n (z k) (hz k)

theorem isIntegralContinuousCocycle_rescaledActionMatrix (hp3 : 3 ≤ p) {h R : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    (hM : isSemilinearModuleData p H a U) (n : ℕ) : isIntegralContinuousCocycle p H (rescaledActionMatrix p (by omega) a U n) := by
  obtain ⟨-, ha, haC, hU, hUC⟩ := hM
  obtain ⟨h0, h1, -⟩ := AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds p hp3 _ (cpTiltData p (by omega))
  exact (untiltCocycleMatrix_cocycle_bounds (cpTiltData p (by omega)) H a U (epsilonSubOne p (by omega)) ha haC hU hUC h0 h1).2.1 n

theorem hasSenDerivAt_evalRescaledVector (hp3 : 3 ≤ p) (hev : evalEquivariantAtTorsion p) {h R : ℕ} (hR : 0 < R)
    {H Hz : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {n : ℕ} {z : Fin h → ℂ_[p]}
    (hM : isSemilinearModuleData p H a U) (hz : isLevelTorsionPoint p n z) (hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)))
    (hfix : ∀ σ ∈ Hz, isTrivialModPow p a n σ)
    {u w : Fin R × (Fin h →₀ ℕ) → ℂ_[p]} (hu : tendstoZeroCofinite p u)
    (hd : hasSenDerivAt p H (rescaledActionMatrix p (by omega) a U n) u w) :
    hasSenDerivAt p Hz (fibreMatrix p U z) (evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z u)
      (evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z w) := by
  have hne : Nonempty (Fin R × (Fin h →₀ ℕ)) := ⟨(⟨0, hR⟩, 0)⟩
  obtain ⟨hbd, heq⟩ := hev hp3 H a U n z hM hz
  have hzc := norm_div_sharpRootEpsilonSubOne_le_one p hp3 n z hz
  have hcoc := isIntegralContinuousCocycle_rescaledActionMatrix p hp3 hM n
  obtain ⟨hw, Hv, hHvo, hHvH, hfx, ht⟩ := hd
  have hrho : ∀ σ ∈ H, tendstoZeroCofinite p (semilinearMatrixAction p (rescaledActionMatrix p (by omega) a U n) σ u) := fun σ hσ =>
    (op_app_c0 (hcoc.1 σ hσ).1 (tendstoZeroCofinite_smul σ hu)).1
  have hE : ∀ σ ∈ H, isTrivialModPow p a n σ →
      evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z (semilinearMatrixAction p (rescaledActionMatrix p (by omega) a U n) σ u) =
        semilinearMatrixAction p (fibreMatrix p U z) σ (evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z u) := by
    intro σ hσ hfσ
    rw [heq σ hσ hfσ u hu, semilinearMatrixAction_eq_sum]
  refine ⟨c0_fin _, Hv ⊓ Hz, by rw [Subgroup.coe_inf]; exact hHvo.inter hHzo, inf_le_right,
    ?_, ?_⟩
  · intro σ hσ hχ
    have hσv : σ ∈ Hv := (Subgroup.mem_inf.1 hσ).1
    have hσz : σ ∈ Hz := (Subgroup.mem_inf.1 hσ).2
    rw [← hE σ (hHvH hσv) (hfix σ hσz), hfx σ hσv hχ]
  · have ht' := ht.mono_left (nhdsWithin_mono _ (fun σ (hσ : σ ∈ {σ | σ ∈ Hv ⊓ Hz ∧
      inertiaCyclotomicChar p σ ≠ 1}) => (⟨(Subgroup.mem_inf.1 hσ.1).1, hσ.2⟩ : σ ∈ {σ | σ ∈ Hv ∧
      inertiaCyclotomicChar p σ ≠ 1})))
    refine squeeze_zero' (Eventually.of_forall fun σ => op_vnorm_nonneg _) ?_ ht'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    obtain ⟨hσvz, -⟩ := hσ
    have hσv := (Subgroup.mem_inf.1 hσvz).1
    have hσz := (Subgroup.mem_inf.1 hσvz).2
    have hr := hrho σ (hHvH hσv)
    have hq0 : tendstoZeroCofinite p ((cyclotomicCharCp p σ - 1)⁻¹ •
        (semilinearMatrixAction p (rescaledActionMatrix p (by omega) a U n) σ u - u) - w) :=
      op_c0_sub (op_c0_smul _ (op_c0_sub hr hu)) hw
    have e : (fun b => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (rescaledActionMatrix p (by omega) a U n) σ u b - u b) - w b) =
        (cyclotomicCharCp p σ - 1)⁻¹ • (semilinearMatrixAction p (rescaledActionMatrix p (by omega) a U n) σ u - u) - w := by
      funext b
      simp [smul_eq_mul]
    have hq : (fun i => (cyclotomicCharCp p σ - 1)⁻¹ *
        (semilinearMatrixAction p (fibreMatrix p U z) σ (evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z u) i -
          evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z u i) - evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z w i) =
        evalRescaledVector p (sharpRootEpsilonSubOne p (by omega) n) z ((cyclotomicCharCp p σ - 1)⁻¹ •
          (semilinearMatrixAction p (rescaledActionMatrix p (by omega) a U n) σ u - u) - w) := by
      rw [evalRescaledVector_sub _ z hzc (op_c0_smul _ (op_c0_sub hr hu)) hw, evalRescaledVector_smul,
        evalRescaledVector_sub _ z hzc hr hu, hE σ (hHvH hσv) (hfix σ hσz)]
      funext i
      simp [smul_eq_mul]
    rw [hq, e]
    exact op_vnorm_le (op_vnorm_nonneg _) fun i => hbd _ hq0 i

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
