import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Analyticity.SeriesValue
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Analyticity.SmallRepresentationBound

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {J : Subgroup X.Au}
theorem norm_natCast_p_padicComplex : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (zC p), norm_zC₂, PadicInt.norm_p]
theorem coeff_bound_exp_sub_one {u : ℂ_[p]} {δ : ℝ} (h : ‖u‖ * p ≤ δ) (h1 : ‖u‖ * p ≤ 1) : Bd 1 δ (ex u - 1) := fun k => by
  rcases k with _ | k
  · simpa [coeff_expSeries₂, -PowerSeries.coeff_zero_eq_constantCoeff] using le_trans (by positivity) h
  rw [map_sub, PowerSeries.coeff_one, if_neg k.succ_ne_zero, sub_zero, coeff_expSeries₂, one_pow, mul_one, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left (norm_factorial_inv_le_pow Fact.out norm_natCast_p_padicComplex _) (by positivity)).trans ?_
  rw [← mul_pow]
  exact (pow_le_of_le_one (by positivity) h1 k.succ_ne_zero).trans h
theorem seriesValue_ex_eq_exp (u z : ℂ_[p]) : powerSeriesValue (ex u) z = exp (z * u) := by
  rw [exp_eq_tsum_div]
  exact tsum_congr fun k => by rw [coeff_expSeries₂]; ring
theorem auxiliary_main_reduction (mo : CompletedChartRingExists) (ck : CircleChartsWithDerivation) (re : RestrictionSmallCharts) (hu : FirstAuxiliaryReduction) (hf : FieldNaturality) (sg : LevelZeroOnSheet) : CornerAnalyticAlongLine := by
  intro p _ X hp t B J l rl j1 ls V hV c hc gc uc
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have l0 : ∀ s, (!![1, l s; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ_[p]) = 1 → l s = 0 := fun s h => by simpa using congrFun (congrFun h 0) 1
  have l1 := l0 1 rl.2.2.2.1
  have lm : ∀ s ∈ J, ∀ s' ∈ J, l (s * s') = l s + l s' := fun s a s' b => by simpa [add_comm] using congrFun (congrFun (rl.2.2.2.2.1 s a s' b) 0) 1
  have c1 : c 1 = 0 := uc V hV 1 J.one_mem (one_smul _ _)
  have eb : ∀ s ∈ J, Bd 1 1 (ex (l s)) := fun s a => series_bounded_expSeries Fact.out norm_natCast_p_padicComplex zero_le_one (by simpa using ls s a)
  have op : ∀ δ > 0, AutomorphismCondition X fun s => s ∈ J ∧ ‖l s‖ * p ≤ δ ∧ Bd 1 δ (c s) := fun δ d => by
    obtain ⟨S, fS, hS⟩ := rl.2.2.2.2.2.1 (δ / p) (by positivity)
    obtain ⟨T, fT, hT⟩ := gc δ d
    refine ⟨S ∪ T, fS.union fT, fun s hs => ?_⟩
    have := hS s (Fx_antitone (Set.union_subset_union_left _ Set.subset_union_left) hs)
    exact ⟨this.1, (le_div_iff₀ (by positivity)).1 (by simpa using this.2 0 1), hT s (Fx_antitone (Set.union_subset_union_left _ Set.subset_union_right) hs)⟩
  have d0 : 0 < ((p : ℝ) ^ 12)⁻¹ := by positivity
  let J' : Subgroup X.Au :=
    { carrier := {s | s ∈ J ∧ ‖l s‖ * p ≤ ((p : ℝ) ^ 12)⁻¹ ∧ Bd 1 ((p : ℝ) ^ 12)⁻¹ (c s)}
      one_mem' := ⟨J.one_mem, by rw [l1]; simp, c1 ▸ series_bounded_zero d0.le⟩
      mul_mem' := fun {s s'} a b => ⟨mul_mem a.1 b.1, by rw [lm s a.1 s' b.1]; exact norm_add_mul_le_ultrametric (by positivity) a.2.1 b.2.1,
        by rw [(hc s a.1).2 s' b.1]; exact series_bounded_add zero_le_one a.2.2 (bd_one_mul zero_le_one (eb s a.1) b.2.2)⟩
      inv_mem' := fun {s} a => by
        have x := lm _ (inv_mem a.1) s a.1
        have y := (hc _ (inv_mem a.1)).2 s a.1
        rw [inv_mul_cancel] at x y
        exact ⟨inv_mem a.1, by rw [eq_neg_of_add_eq_zero_left (l1.symm.trans x).symm, norm_neg]; exact a.2.1,
          by rw [eq_neg_of_add_eq_zero_left (c1.symm.trans y).symm]; exact series_bounded_neg (bd_one_mul zero_le_one (eb _ (inv_mem a.1)) a.2.2)⟩ }
  let ρ := fun K z s => affineMultiplicationMatrix K z (K + 1) (ex (l s)) (c s)
  have rc : ∀ K (z : ℂ_[p]), ‖z‖ < 1 → IsUnramifiedContinuousRep X t B J' (ρ K z) := fun K z hz => by
    refine ⟨rl.1, rl.2.1, fun s a => rl.2.2.1 a.1, by simp only [ρ, l1, c1, expSeries_zero₃, affineMultiplicationMatrix_one], fun s a s' b => ?_, fun δ d => ?_, fun W w s hs e => ?_⟩
    · simp only [ρ]
      rw [affineMultiplicationMatrix_mul (eb s a.1) (hc s a.1).1 (eb s' b.1) (hc s' b.1).1 hz (.inl ⟨le_rfl, rfl⟩), lm s a.1 s' b.1, expSeries_add₂, (hc s a.1).2 s' b.1]
    · obtain ⟨S, fS, hS⟩ := op _ (lt_min d d0)
      refine ⟨S, fS, fun s hs => ?_⟩
      obtain ⟨a, b, e⟩ := hS s hs
      exact ⟨⟨a, b.trans (min_le_right _ _), series_bounded_mono e zero_le_one le_rfl (min_le_right _ _)⟩, fun i j => (am_norm (coeff_bound_exp_sub_one b (ls s a)) e hz i j).trans (min_le_left _ _)⟩
    · obtain ⟨a, b⟩ := rl.2.2.2.2.2.2 W w s hs e
      have x := l0 s b
      have y := uc W w s a e
      exact ⟨⟨a, by rw [x]; simp, y ▸ series_bounded_zero d0.le⟩, by simp only [ρ, x, y, expSeries_zero₃, affineMultiplicationMatrix_one]⟩
  have z0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
  have r0 : IsUnramifiedContinuousRep X t B J' (n := 0) 1 := by
    obtain ⟨a, b, e, -, -, f, g⟩ := rc 0 0 z0
    exact ⟨a, b, e, rfl, fun _ _ _ _ => Subsingleton.elim _ _, fun δ d => (f δ d).imp fun S h => ⟨h.1, fun s hs => ⟨(h.2 s hs).1, fun i => i.elim0⟩⟩, fun W w s hs e => ⟨(g W w s hs e).1, rfl⟩⟩
  obtain ⟨M, hM⟩ := field_bounded_of_small_rep hp mo ck re hu sg r0 (fun s a => j1 a.1) hV
  let θ : ∀ K : ℕ, ℂ_[p] → Fin (K + 1) → ℂ_[p] := fun K z i => th X t (ρ K z) V i.castSucc (Fin.last _)
  have tb : ∀ K z, ‖z‖ < 1 → ∀ i, ‖θ K z i‖ ≤ M := fun K z hz i => hM _ _ (rc K z hz) (fun s a => am_norm (coeff_bound_exp_sub_one a.2.1 (ls s a.1)) a.2.2 hz) _ _
  have nat : ∀ K L (z w : ℂ_[p]), ‖z‖ < 1 → ‖w‖ < 1 → (L ≤ K ∧ w = z ∨ L < K ∧ w = 0) → θ L w (Fin.last L) = ∑ j : Fin (K + 1), truncatedSeriesCoordinate L w L (PowerSeries.X ^ (j : ℕ)) * θ K z j := fun K L z w hz hw r => by
    have := congrFun (congrFun ((hf p X hp t B J' _ _ (rc K z hz) V hV).1 J' _ _ (affineMultiplicationMatrix L w (K + 1) 1 0) (rc L w hw) ((op 1 one_pos).imp fun S h => ⟨h.1, fun s hs => by
      have a := (h.2 s hs).1
      simp only [ρ]
      rw [affineMultiplicationMatrix_mul series_bounded_one (series_bounded_zero le_rfl) (eb s a) (hc s a).1 hw r, affineMultiplicationMatrix_mul (eb s a) (hc s a).1 series_bounded_one (series_bounded_zero le_rfl) hw (.inl ⟨le_rfl, rfl⟩)]
      simp⟩)) (Fin.last L).castSucc) (Fin.last _)
    have u : ∀ m : Fin (L + 1), (m : ℕ) ≤ L := fun m => Nat.lt_succ_iff.1 m.2
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := L + 1)] at this
    simpa only [affineMultiplicationMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, Fin.is_lt, u, if_true, lt_irrefl, if_false, Nat.not_succ_le_self, le_refl, series_rd_zero, one_mul, mul_one,
      zero_mul, mul_zero, add_zero, zero_add, Finset.sum_const_zero] using this.symm
  have eb : Bd 1 M (PowerSeries.mk fun k => θ k 0 (Fin.last k)) := fun k => by simpa using tb k 0 z0 _
  refine ⟨_, M, eb, fun z hz => ?_, ?_⟩
  · have e1 : cr X t (fun s => exp (z * l s)) (fun s => ∑' k, (c s).coeff k * z ^ k) V = θ 0 z (Fin.last 0) := by
      have : (fun s => !![exp (z * l s), ∑' k, (c s).coeff k * z ^ k; 0, 1]) = ρ 0 z := by
        funext s; ext i j
        fin_cases i <;> fin_cases j <;> simp [ρ, affineMultiplicationMatrix, series_rd_order_zero_eq_seriesValue, seriesValue_ex_eq_exp]
        rfl
      rw [cr, this]; rfl
    have e2 : ∀ K, ∑ j ∈ Finset.range K, θ j 0 (Fin.last j) * z ^ j = θ 0 z (Fin.last 0) - z ^ K * θ K z (Fin.last K) := fun K => by
      rw [nat K 0 z z hz hz (.inl ⟨K.zero_le, rfl⟩), Fin.sum_univ_castSucc, series_rd_order_zero_eq_seriesValue, seriesValue_X_pow, Fin.val_last, add_sub_cancel_right, Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [nat K j z 0 hz z0 (.inr ⟨j.2, rfl⟩), series_rd_order_zero_eq_seriesValue, seriesValue_X_pow, Finset.sum_eq_single j.castSucc (fun m _ h => by
        rw [series_rd_at_zero_eq_coeff le_rfl, PowerSeries.coeff_X_pow, if_neg fun e => h (Fin.ext e.symm), zero_mul]) (by simp), series_rd_at_zero_eq_coeff le_rfl]
      simp [mul_comm]
    have e3 : Tendsto (fun K => z ^ K * θ K z (Fin.last K)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun K => ‖z‖ ^ K * M) (fun K => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).mul_const M)
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left (tb K z hz _) (by positivity)
    rw [e1]
    refine tendsto_nhds_unique ?_ (summable_norm_coeff_mul_pow₃ eb hz).of_norm.hasSum.tendsto_sum_nat
    simp only [PowerSeries.coeff_mk, e2]
    simpa using e3.const_sub (θ 0 z (Fin.last 0))
  · have : (fun s => !![1, 0, (c s).coeff 0; l s, 1, (c s).coeff 1; 0, 0, 1]) = ρ 1 0 := by
      funext s; ext i j
      fin_cases i <;> fin_cases j <;> simp [ρ, affineMultiplicationMatrix, series_rd_at_zero_eq_coeff, coeff_expSeries₂, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X, -PowerSeries.coeff_zero_eq_constantCoeff]
    rw [this, PowerSeries.coeff_mk]; rfl
end ProPGrothendieck.PadicSimpsonCocycles
