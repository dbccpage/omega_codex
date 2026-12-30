import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Steps

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open RamanujanBound.Change.Constant (Levi Rad levi radical blocks)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
namespace GeneralLinearForms.Arcs.ZetaIntegralContinuation
variable {E : Type} [Field E] [NumberField E] {r r' n : ℕ}

theorem isCompact_arch {K : Set (RealMat r r E)} (hK : IsCompact K) (hu : ∀ x ∈ K, IsUnit (of x.curry)) :
    IsCompact {y : GL (Fin r) (mixedEmbedding.mixedSpace E) | (fun p : Fin r × Fin r => y.1 p.1 p.2) ∈ K} := by
  have he : IsEmbedding (Units.val : GL (Fin r) (mixedEmbedding.mixedSpace E) → _) := by
    refine Units.isEmbedding_val_mk' (f := fun A => A⁻¹) (fun A hA => ?_) fun u => (Matrix.coe_units_inv u).symm
    refine (continuousAt_matrix_inv A ?_).continuousWithinAt
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).1 hA
    rw [← hu]; exact NormedRing.inverse_continuousAt u
  have hc : Continuous fun x : RealMat r r E => (of x.curry : Matrix (Fin r) (Fin r) _) :=
    continuous_matrix fun i j => continuous_apply (i, j)
  rw [he.isCompact_iff]
  convert hK.image hc using 1
  ext A
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, hu⟩ := hu x hx
    refine ⟨u, ?_, hu⟩
    show (fun p : Fin r × Fin r => u.1 p.1 p.2) ∈ K
    rw [hu]; exact hx

theorem norm_sub_le_one {v : Place E} {x y : Loc v} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

theorem fin_part {x : GA r E} (hx : x ∈ unitsOff r ∅) : (Spectrum.archGL (compArch x))⁻¹ * x ∈ Spectrum.principal r 1 E := by
  rw [Spectrum.mem_principal]
  refine ⟨by simp [Spectrum.compArch_archGL], fun v => ?_⟩
  have h := mem_unitsOff_empty.1 hx
  have e : comp v ((Spectrum.archGL (compArch x))⁻¹ * x) = comp v x := by simp [Spectrum.comp_archGL]
  have one : ∀ i j : Fin r, ‖(1 : Matrix (Fin r) (Fin r) (Loc v)) i j‖ ≤ 1 := fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  rw [e, ← map_inv]
  constructor
  · intro i j
    rw [Nat.cast_one, norm_one]
    exact norm_sub_le_one ((h i j).1 v) (one i j)
  · intro i j
    rw [Nat.cast_one, norm_one]
    exact norm_sub_le_one ((h i j).2 v) (one i j)

theorem exists_compact {φ : RealMat r r E → ℂ} (hφ : Bump φ) :
    ∃ Ω : Set (GA r E), IsCompact Ω ∧ ∀ x ∈ unitsOff r ∅, realMat (x : GA r E).1 ∈ tsupport φ → x ∈ Ω := by
  refine ⟨_, ((isCompact_arch hφ.2.1 hφ.2.2).image Spectrum.continuous_archGL).mul (Spectrum.isCompact_principal (N := 1)), fun x hx h => ?_⟩
  exact ⟨_, ⟨compArch x, h, rfl⟩, _, fin_part hx, by simp⟩

theorem continuous_realMat {a b : ℕ} : Continuous (realMat : Mat a b E → _) :=
  continuous_pi fun p => continuous_arch.comp (continuous_apply_apply p.1 p.2)

theorem contDiff_trace (ξ : Mat r r E) : ContDiff ℝ ∞ fun x : RealMat r r E => tr (ξ.map arch * of x.curry).trace := by
  refine (ContinuousLinearMap.contDiff (E := mixedEmbedding.mixedSpace E) (tr (F := E))).comp ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, of_apply, Function.curry]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ _ (j, i))

theorem bump_archMatrixCharacter {φ : RealMat r r E → ℂ} (hφ : Bump φ) (ξ : Mat r r E) : Bump (archMatrixCharacterTwist φ ξ) := by
  refine ⟨hφ.1.mul ?_, hφ.2.1.mul_right, fun x hx => hφ.2.2 x (tsupport_mul_subset_left hx)⟩
  simp only [Real.fourierChar_apply]
  refine ContDiff.cexp (ContDiff.mul ?_ contDiff_const)
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_trace ξ))

theorem psi_at {v : Place E} {x : Loc v} (hx : ‖x‖ ≤ 1) : psi (adeleAt v x) = 1 := psi_adeleAt hx

theorem norm_trace_le {v : Place E} {A B : Matrix (Fin r) (Fin r) (Loc v)} (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ‖(A * B).trace‖ ≤ 1 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hA _ _) (norm_nonneg _) (hB _ _)

theorem norm_le_iff {v : Place E} {x : Mv r v} : ‖x‖ ≤ 1 ↔ ∀ i j, ‖x i j‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one]

theorem truncatedLocalMatrixCharacter_eq {v : Place E} {ξ : Mat r r E} (h : ∀ i j, ‖ev v (ξ i j)‖ ≤ 1) (x : Mv r v) : truncatedLocalMatrixCharacter v ξ x = if ‖x‖ ≤ 1 then 1 else 0 := by
  unfold truncatedLocalMatrixCharacter
  split_ifs with hx
  · rw [psi_at (norm_trace_le (A := ξ.map (ev v)) (B := of x) (fun i j => h i j) (norm_le_iff.1 hx))]; rfl
  · rfl

theorem truncatedLocalMatrixCharacter_zero {v : Place E} {ξ : Mat r r E} (h : ∀ i j, ‖ev v (ξ i j)‖ ≤ 1) : truncatedLocalMatrixCharacter v ξ = truncatedLocalMatrixCharacter v 0 := by
  ext x; rw [truncatedLocalMatrixCharacter_eq h, truncatedLocalMatrixCharacter_eq (ξ := 0) (by simp)]

theorem step_truncatedLocalMatrixCharacter (v : Place E) (ξ : Mat r r E) : IsStep (truncatedLocalMatrixCharacter v ξ) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hc : Continuous fun y : Mv r v => (ξ.map (ev v) * of y).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, of_apply]; fun_prop
    have h1 : ∀ᶠ y in 𝓝 x, ‖(ξ.map (ev v) * of y).trace - (ξ.map (ev v) * of x).trace‖ < 1 := by
      have := hc.continuousAt (x := x) (Metric.ball_mem_nhds _ one_pos)
      filter_upwards [this] with y hy
      simpa [dist_eq_norm] using hy
    filter_upwards [h1, Metric.ball_mem_nhds x one_pos] with y hy hy2
    have h2 : ∀ i j, ‖y i j - x i j‖ ≤ 1 := norm_le_iff.1 (show ‖y - x‖ ≤ 1 from (by simpa [dist_eq_norm] using hy2 : ‖y - x‖ < 1).le)
    have h3 : ‖y‖ ≤ 1 ↔ ‖x‖ ≤ 1 := by
      rw [norm_le_iff, norm_le_iff]
      refine ⟨fun h i j => ?_, fun h i j => ?_⟩
      · simpa using norm_sub_le_one (h i j) (h2 i j)
      · simpa using norm_sub_le_one (h i j) (show ‖x i j - y i j‖ ≤ 1 by rw [norm_sub_rev]; exact h2 i j)
    unfold truncatedLocalMatrixCharacter
    simp only [h3]
    have := psi_at hy.le
    rw [map_sub, AddChar.map_sub_eq_div, div_eq_one] at this
    rw [this]
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Mv r v) 1) fun x hx => ?_
    unfold truncatedLocalMatrixCharacter
    rw [if_neg (by simpa using hx)]

theorem eventually_int {a b : ℕ} (x : Mat a b E) : ∀ᶠ v in cofinite, ∀ i j, ‖ev v (x i j)‖ ≤ 1 :=
  eventually_all.2 fun i => eventually_all.2 fun j => eventually_norm_le _

theorem ker_eq (φ : RealMat r r E → ℂ) (ξ x : Mat r r E) :
    cellTest φ ∅ 1 0 x * psi (ξ * x).trace = archMatrixCharacterTwist φ ξ (realMat x) * ∏ᶠ v, truncatedLocalMatrixCharacter v ξ fun i j => ev v (x i j) := by
  have hS := ((eventually_int ξ).and (eventually_int x))
  rw [eventually_cofinite] at hS
  have hoff : ∀ v ∉ hS.toFinset, (∀ i j, ‖ev v (ξ i j)‖ ≤ 1) ∧ ∀ i j, ‖ev v (x i j)‖ ≤ 1 := fun v hv => by
    by_contra h; exact hv (hS.mem_toFinset.2 h)
  have he : ∀ v, ev v (ξ * x).trace = (ξ.map (ev v) * of fun i j => ev v (x i j)).trace := fun v => by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [finprod_eq_prod_of_mulSupport_subset (s := hS.toFinset) _ (fun v hv => by
    by_contra h
    exact hv (by beta_reduce; rw [truncatedLocalMatrixCharacter_eq (hoff v h).1, if_pos (norm_le_iff.2 (hoff v h).2)]))]
  unfold cellTest
  split_ifs with hx
  · have hx' : ∀ v i j, ‖ev v (x i j)‖ ≤ 1 := fun v i j => by simpa using hx i j v
    rw [psi_eq_prod (S := hS.toFinset) fun v hv => by rw [he]; exact norm_trace_le (hoff v hv).1 (hoff v hv).2]
    unfold archMatrixCharacterTwist
    have ha : arch (ξ * x).trace = (ξ.map arch * of (realMat x).curry).trace := by
      simp [Matrix.trace, Matrix.mul_apply, realMat]
    rw [ha, Circle.coe_mul, ← mul_assoc]
    congr 1
    refine (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun v _ => ?_)
    unfold truncatedLocalMatrixCharacter
    rw [if_pos (norm_le_iff.2 (hx' v)), he]; rfl
  · obtain ⟨i, j, v, h⟩ : ∃ i j v, ¬‖ev v (x i j)‖ ≤ 1 := by
      by_contra h; push Not at h; exact hx fun i j v => by simpa using h i j v
    rw [zero_mul, Finset.prod_eq_zero (i := v) (hS.mem_toFinset.2 fun h' => h (h'.2 i j)), mul_zero]
    unfold truncatedLocalMatrixCharacter
    rw [if_neg fun h' => h ((norm_le_iff (x := fun i j => ev v (x i j))).1 h' i j)]

end GeneralLinearForms.Arcs.ZetaIntegralContinuation
