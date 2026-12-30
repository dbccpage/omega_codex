import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SmallTransports.SumsAlongPaths
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Flow
open Filter Topology Matrix Two.Hecke MumfordTateTateForms.LG

variable (ι : ℂ ≃+* ℂ_[2]) {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} (Φ : Raw K₀ n g) {Z : LevelRing.Lin n g}
  {c : Fin g → ℕ} {w : Fin n → ℂ} {r : ℝ}

def periodMap (w v : Fin n → ℂ) : Fin n → ℂ := sumMap ι (Φ.sec w · - w) (Φ.y v - Φ.y w)

theorem tendsto_linear {σ τ : Type} [Fintype σ] (L : (σ → ℂ) →ₗ[ℂ] τ → ℂ) :
    Tendsto L (comap (ι ∘ ·) (𝓝 0)) (comap (ι ∘ ·) (𝓝 0)) := by
  classical
  have h : Continuous ((LinearMap.toMatrix' L).map ι *ᵥ ·) := by fun_prop
  refine tendsto_comap_iff.2 (((h.tendsto' 0 0 (mulVec_zero _)).comp tendsto_comap).congr fun s => ?_)
  ext i
  simpa using ((ι : ℂ →+* ℂ_[2]).map_mulVec (LinearMap.toMatrix' L) s i).symm

theorem hasBasis_small_matrix (h : Function.Injective Z) :
    (small ι n).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {s | ∀ i j, ‖ι (Z s i j)‖ ≤ ε} := by
  let L : (Fin n → ℂ) →ₗ[ℂ] Fin g × Fin g → ℂ := .pi fun k => entryLinearMap ℂ ℂ k.1 k.2 ∘ₗ Z
  obtain ⟨R, hR⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun _ _ e =>
    h (Matrix.ext fun i j => congrFun e (i, j)))
  rw [small, ← comap_eq_of_inverse R (congrArg DFunLike.coe hR) (tendsto_linear ι L) (tendsto_linear ι R)]
  refine ((Metric.nhds_basis_closedBall.comap _).comap _).congr (fun _ => .rfl) fun ε h => ?_
  ext s
  simp [pi_norm_le_iff_of_nonneg h.le, L]

variable {ι Φ}

theorem hasRadius (hF : Φ.Fam l) (hw : w ∈ Φ.T) {F : Fn n} (h : Converges ι Φ w r F) :
    HasRadius ι r (F ∘ Φ.sec w) := ⟨hF.mem_analyticSubring_of_analyticAt hw h.1, h.2⟩

variable [Fact l.Prime] (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hw : w ∈ Φ.T) (disc : HasSmallDisc ι Φ l w)
include disc

theorem map_nearby : (nearby ι Φ w).map (Φ.y · - Φ.y w) = small ι n := by
  refine map_injective (m := (ι ∘ ·)) ι.injective.comp_left ?_
  rw [small, map_comap_of_surjective ι.surjective.comp_left, ← sub_self (ι ∘ Φ.y w), sub_eq_add_neg,
    ← map_add_right_nhds, disc.onto.antisymm Disc.tendsto_coordinates_nearby, Filter.map_map, Filter.map_map]
  congr 1
  ext
  simp [sub_eq_add_neg]

include hS hF hw

theorem section_mem_convergent (i) : (Φ.sec w · i) ∈ convergent ι n := by
  obtain ⟨r, hr, -, per, -⟩ := disc.converges
  obtain ⟨R, hR⟩ := Z.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hS.rng.1)
  refine LevelRing.W.of_congr (LevelRing.W.ca_nz R (Q := fun ξ => Φ.P (Φ.sec w ξ)) (fun i j => ?_) ?_ i)
    ((hF.sec_mem hw).mono fun ξ h => ?_)
  · simp only [period_eq_two_pi_I_mul_periodMatrix]
    exact mul_mem (LevelRing.W.const_mem_convergentGerms _) ((hasRadius hF hw (per ..)).mem hr)
  · obtain ⟨A, det, e⟩ := LevelRing.W.P_eq hF hS hw
    rwa [(hF.chart.2 w hw).2.1, e, LevelRing.W.rightBlock_mul_periods]
  · obtain ⟨A, det, e⟩ := LevelRing.W.P_eq hF hS h
    simp only [e, LevelRing.W.normalize_mul_periods det]
    exact congrFun (LinearMap.congr_fun hR _) i

theorem isConvergentMap_section : IsConvergentMap ι (Φ.sec w · - w) :=
  ⟨sub_eq_zero.2 (hF.chart.2 w hw).2.1, fun i => sub_mem (section_mem_convergent hS hF hw disc i) (LevelRing.W.const_mem_convergentGerms _)⟩

omit [Fact l.Prime] hS disc in
theorem eventually_section_coordinates : ∀ᶠ s in 𝓝 0, Φ.sec w (Φ.y (w + s) - Φ.y w) = w + s :=
  ((continuous_const_add w).tendsto' 0 w (add_zero w)).eventually (eventually_section_coordinate_sub hF hw)

theorem isConvergentMap_coordinates : IsConvergentMap ι fun s => Φ.y (w + s) - Φ.y w := by
  refine ⟨by simp, LevelRing.W.mem_convergentGerms_of_jacobian_ne_zero (u := fun s => Φ.y (w + s) - Φ.y w)
    (((hF.chart.1 w hw).comp_of_eq (f := (w + ·)) (by fun_prop) (add_zero w)).sub analyticAt_const) (by simp)
    (section_mem_convergent hS hF hw disc) (fun i => ?_) (LevelRing.W.sec_det hF hw)⟩
  have coordinate : (· i) ∈ convergent ι n :=
    ⟨analyticAt_pi_iff.1 analyticAt_id i, by rw [LevelRing.W.T_X]; exact LevelRing.W.mem_convergentSeries_of_polynomialGrowth (hasPolynomialGrowthCoeff_X i)⟩
  exact LevelRing.W.of_congr (add_mem (LevelRing.W.const_mem_convergentGerms (w i)) coordinate)
    ((eventually_section_coordinates hF hw).mono fun s e => congrFun e.symm i)

theorem map_periodMap : (nearby ι Φ w).map (periodMap ι Φ w) = small ι n := by
  have sec := isConvergentMap_section hS hF hw disc
  have y := isConvergentMap_coordinates hS hF hw disc
  refine (Filter.map_map (m := (Φ.y · - Φ.y w)) (m' := sumMap ι (Φ.sec w · - w))).symm.trans ?_
  rw [map_nearby disc]
  exact le_antisymm sec.tendsto_small (le_map_of_right_inverse
    (y.eventually_inverse sec ((eventually_section_coordinates hF hw).mono fun s e => by simp [e])) y.tendsto_small)

theorem eventually_sumsTo_val (hr : 0 < r) : ∀ᶠ v in nearby ι Φ w, ∀ F, Converges ι Φ w r F →
    SumsTo ι (fun z => F (w + z • periodMap ι Φ w v)) (ι.symm (Φ.val ι.toRingHom w (ι ∘ Φ.y v) F)) := by
  have y := isConvergentMap_coordinates hS hF hw disc
  have line := tendsto_line.comp (map_periodMap hS hF hw disc).le
  have inverse := (isConvergentMap_section hS hF hw disc).eventually_inverse y
    ((hF.chart.2 w hw).2.2.mono fun ξ e => by simp [e])
  filter_upwards [Tendsto.eventually (map_nearby disc).le inverse, line.eventually (eventually_isPath ι one_pos),
    (y.tendsto_paths.comp line).eventually (eventually_sumsTo_of_hasRadius hr)] with v inverse path sums F h
  convert sumsTo_congr (sums _ (hasRadius hF hw h))
    ((path.tendsto.eventually (eventually_section_coordinates hF hw)).mono fun _ => congrArg F) using 1
  · rfl
  · simp only [Function.comp_apply, periodMap, inverse, taylorSum, Pi.sub_apply, map_sub]
    rfl

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Flow
