import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.AdelicConvolution
import Gln.GaussianModel.AllRanks.CuspForms.InvariantMeasure

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Infinity.True.ResonantSeries

open NumberField MeasureTheory Filter Topology GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change
open Spectrum (archGL principal)
open Grand.Cusp (height height_pos)
open Capelli (Mat mat)
open scoped Classical ENNReal Pointwise

noncomputable section

variable {n N : ℕ} {E : Type} [Field E] [NumberField E] (ι : GL (Fin n) ℂ ≃ₜ* GL (Fin n) (mixedEmbedding.mixedSpace E)) {b : Mat n → ℂ} {B : Set (GA n E)}

def OrbitMeetsAtMost (B : Set (GA n E)) (y : GA n E) (M : ℕ) : Prop := ∀ g, ∑' γ, B.indicator (1 : GA n E → ℝ≥0∞) (y⁻¹ * (global γ * g)) ≤ M

theorem exists_doubling (near : B ∈ 𝓝 1) (c : IsCompact B) {T} (t : IsCompact T) : ∃ N : ℕ, ∀ {y M}, OrbitMeetsAtMost B y M → ∀ a ∈ T, OrbitMeetsAtMost B (y * a) (M * N) := by
  obtain ⟨s, -, cover⟩ := (t.mul c).elim_nhds_subcover (fun x => (· * x⁻¹) ⁻¹' B) fun x _ => (continuous_mul_const _).tendsto' x 1 (by simp) near
  refine ⟨s.card, fun {y M} h a m g => le_trans (b := ∑' γ, ∑ x ∈ s, B.indicator 1 (y⁻¹ * (global γ * (g * x⁻¹)))) (ENNReal.tsum_le_tsum fun γ => ?_) ?_⟩
  · refine Set.indicator_apply_le' (fun i => ?_) (by simp)
    obtain ⟨x, p, q⟩ := Set.mem_iUnion₂.1 (cover (Set.mul_mem_mul m i))
    refine le_trans ?_ (Finset.single_le_sum (f := fun x => B.indicator (1 : GA n E → ℝ≥0∞) (y⁻¹ * (global γ * (g * x⁻¹)))) (by simp) p)
    rw [Set.indicator_of_mem (by simpa [mul_assoc] using q)]; rfl
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact (Finset.sum_le_sum fun x _ => h _).trans (by simp [mul_comm])

variable [NeZero n]

theorem exists_orbitMeetsAtMost_le_height_pow (near : B ∈ 𝓝 1) (c : IsCompact B) : ∃ (s : ℕ) (C : ℝ), ∀ y, ∃ γ M, OrbitMeetsAtMost B ((global γ)⁻¹ * y) M ∧ M ≤ C * height y ^ s := by
  obtain ⟨⟨M, start⟩, S, compact, red⟩ := And.intro (exists_multiplicity c) (reduction n E)
  obtain ⟨⟨A, last⟩, D, siegel⟩ := And.intro (exists_doubling near c compact) (Grand.Cusp.height_siegel compact)
  obtain ⟨N, step⟩ := exists_doubling near c ((isCompact_closedBall 0 1).image (continuous_torus (E := E)))
  refine ⟨N, M * (N * D ^ N) * A, fun y => ?_⟩
  obtain ⟨γ, t, -, c, mem, rfl⟩ := red y
  obtain ⟨z, u, le, eq⟩ := Bounded.exists_shift E t
  let k := ⌊Bounded.spread t⌋₊ + 1
  have power (j : ℕ) : OrbitMeetsAtMost B (Spectrum.centre z * torus E ((j : ℝ) • (k : ℝ)⁻¹ • u)) (M * N ^ j) := by
    induction j with
    | zero =>
      intro g
      have := ENat.toENNReal_le.2 (start ((Spectrum.centre z)⁻¹ * g))
      rw [← ENNReal.tsum_set_one, tsum_subtype _ fun _ => 1] at this
      simpa [Set.indicator_apply, (Spectrum.commute_centre z _).inv_left.left_comm] using this
    | succ j ih =>
      rw [Nat.cast_succ j, add_smul, one_smul, torus_add, pow_succ, ← mul_assoc, ← mul_assoc]
      refine step ih _ ⟨_, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_natCast]
      exact inv_mul_le_one_of_le₀ (le.trans (Nat.lt_succ_floor _).le) k.cast_nonneg
  replace power := power k
  rw [smul_inv_smul₀ (by positivity), ← eq] at power
  refine ⟨γ, M * N ^ k * A, by simpa only [mul_assoc, inv_mul_cancel_left] using last power c mem, ?_⟩
  have : (N : ℝ) ^ ⌊Bounded.spread t⌋₊ ≤ (D * height (torus E t * c)) ^ N := by
    grw [← pow_le_pow_left₀ (Real.exp_nonneg _) (siegel t c mem).1 N, show (N : ℝ) ≤ Real.exp N by linarith [Real.add_one_le_exp N], ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      Nat.floor_le Bounded.spread_nonneg, mul_comm]
  push_cast; grw [mul_assoc (global γ), Grand.Cusp.height_global_mul, pow_succ, this, mul_pow]; exact le_of_eq (by ring)

variable (n E) in
theorem exists_mean : ∃ s : ℕ, ∀ B ∈ 𝓝 (1 : GA n E), ∃ C ≥ 0, ∀ {U : GA n E → ℝ≥0∞} {y X}, Measurable U → (∀ γ g, U (global γ * g) = U g) →
    (∀ z ∈ B, X ≤ U (y * z)) → X ≤ .ofReal (C * height y ^ s) * ∫⁻ g, U g ∂vol n E := by
  obtain ⟨W, compact, wide⟩ := exists_compact_mem_nhds (1 : GA n E)
  refine (exists_orbitMeetsAtMost_le_height_pow wide compact).imp fun s ⟨C, few⟩ _ near => ?_
  obtain ⟨B, near, sub, c⟩ := local_compact_nhds (inter_mem near wide)
  have pos := Measure.measure_pos_of_mem_nhds .haar near; have fin := c.measure_ne_top (μ := .haar)
  refine ⟨|C| / Measure.haar.real B, by positivity, fun {U y X} m left le => ?_⟩
  obtain ⟨δ, M, few, big⟩ := few y
  have := height_pos y
  rw [div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos (y := Measure.haar.real B) (ENNReal.toReal_pos pos.ne' fin), ofReal_measureReal fin, ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl pos.ne') (.inl fin), ← lintegral_const_mul _ m, ← lintegral_indicator_const c.measurableSet,
    ← lintegral_mul_left_eq_self _ ((global δ)⁻¹ * y)⁻¹]
  refine le_trans (lintegral_mono (g := fun g => W.indicator 1 (((global δ)⁻¹ * y)⁻¹ * g) * U g) fun g => Set.indicator_apply_le' (fun i => ?_) (by simp)) ?_
  · dsimp only; rw [Set.indicator_of_mem (sub i).2]; simpa [mul_assoc, left] using le _ (sub i).1
  rw [← lintegral_unfold (((measurable_one.indicator compact.measurableSet).fun_comp (measurable_const_mul _)).fun_mul m)]
  refine lintegral_mono fun g => ?_
  simp only [left]; grw [ENNReal.tsum_mul_right, few g, ← le_abs_self, ← big]; simp

theorem exists_sup (ne : N ≠ 0) : ∃ s : ℕ, ∀ {b}, IsKernel 1 b → ∃ C ≥ 0, ∀ {u : GA n E → ℂ} {A}, 0 ≤ A → IsCuspFormOfLevel N u →
    ∫⁻ y, .ofReal (‖u y‖ / Real.exp |detPos y|) ∂vol n E ≤ .ofReal A → ∀ y, ‖smear ι b u y‖ ≤ C * A * gauge s y := by
  refine (exists_mean n E).imp fun s mean b k => ?_
  obtain ⟨S, sub, c, L, pL, -, near⟩ := exists_under k
  have lim : Tendsto (fun z : GA n E => mat (ι.symm (compArch z))⁻¹) (𝓝 1) (𝓝 one) :=
    (Capelli.isInducing_mat.continuous.comp' ((map_continuous ι.symm).comp' continuous_compArch).fun_inv).tendsto' _ _ (by simp; rfl)
  obtain ⟨B, mem, good, compact⟩ := local_compact_nhds ((Spectrum.eventually_principal ne).and (lim.eventually near))
  obtain ⟨⟨C, pC, mean⟩, T, slab⟩ := And.intro (mean B mem) (exists_subset_slab_of_isCompact₂ (compact.mul (c.image_of_continuousOn ((continuousOn_lift ι).mono sub).inv)))
  refine ⟨C * L * T.exp * volume.real S, by positivity, fun {u A} pA h le y => ?_⟩
  have := h.continuous; have := height_pos y; have := gauge_pos s y
  let V (y : GA n E) : ℝ≥0∞ := .ofReal (L * T.exp * Real.exp |detPos y|)
  have meas : Measurable fun z : GA n E × Mat n => V y * ENNReal.ofReal (‖u (z.1 * (lift ι z.2)⁻¹)‖ / Real.exp |detPos (z.1 * (lift ι z.2)⁻¹)|) :=
    (show Continuous fun y => ‖u y‖ / Real.exp |detPos y| by fun_prop (disch := simp)).measurable.ennreal_ofReal.const_mul _ |>.fun_comp (by fun_prop)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((mean (y := y) (meas.lintegral_prod_right' (ν := volume.restrict S)) (by simp [mul_assoc, h.left]) fun z i => ?_).trans ?_)
  · obtain ⟨level, unit, under, -⟩ := good i
    have swap := (Spectrum.commute_archGL (Spectrum.mem_principal.1 level).1 (compArch z)).mul_inv_cancel
    rw [← (h.smear ι k).level _ level, ← swap, mul_inv_cancel_left, ← mul_assoc,
      show (archGL (compArch z))⁻¹ = lift ι (mat (ι.symm (compArch z))⁻¹) by simp [lift, toGL_mat], smear_mul ι k unit, smear,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) fun m o => by simp [under.2 m o], ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans (setLIntegral_mono' c.measurableSet fun m j => ?_)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← mul_div_assoc]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (Real.exp_pos _)).2 ?_)
    have : |detPos (y * z * (lift ι m)⁻¹)| ≤ |detPos y| + T := by
      rw [mul_assoc, detPos_mul]; exact (abs_add_le ..).trans (add_le_add le_rfl (mem_boundedDeterminantSet_iff.1 (slab (Set.mul_mem_mul i ⟨m, j, rfl⟩))))
    dsimp only; grw [norm_mul, under.1 m j, this, Real.exp_add]; exact le_of_eq (by ring)
  rw [lintegral_lintegral_swap meas.aemeasurable]
  refine le_trans (b := .ofReal (C * height y ^ s) * ∫⁻ _ in S, V y * .ofReal A) ?_ ?_
  · gcongr with m
    dsimp only; grw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_vol_mul (f := fun y => .ofReal (‖u y‖ / Real.exp |detPos y|)) (by simp [h.left]), le]
  rw [setLIntegral_const, ← ofReal_measureReal c.measure_ne_top, ← ENNReal.ofReal_mul' pA, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), gauge, Real.rpow_natCast]
  exact le_of_eq (congrArg _ (by ring))

end

end FormsAsCovers.Infinity.True.ResonantSeries
