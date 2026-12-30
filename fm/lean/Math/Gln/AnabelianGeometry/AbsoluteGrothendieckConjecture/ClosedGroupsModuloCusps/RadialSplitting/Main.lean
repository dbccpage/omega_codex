import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.GenericRadiusEigenvalues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SplittingStatements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.W71.Ch Filter Topology PowerSeries Matrix
noncomputable section

theorem e1_lim {E : Type} [MetricSpace E] [CompleteSpace E] (U : Ultrafilter ℕ) (x : ℕ → E)
    (hx : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ᶠ m in (U : Filter ℕ), ∃ k ∈ K, dist (x m) k < ε) :
    ∃ l, Tendsto x U (𝓝 l) := by
  refine CompleteSpace.complete (f := Filter.map x U) (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩)
  obtain ⟨K, hK, h1⟩ := hx (ε / 4) (by linarith)
  obtain ⟨t, ht, h2⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 4) (by linarith)
  have h3 : (⋃ y ∈ t, x ⁻¹' Metric.ball y (ε / 2)) ∈ U := by
    filter_upwards [h1] with m ⟨k, hk, hd⟩
    obtain ⟨y, hy, h4⟩ := Set.mem_iUnion₂.mp (h2 hk)
    refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    have := dist_triangle (x m) k y
    simp only [Set.mem_preimage, Metric.mem_ball] at h4 ⊢
    linarith
  obtain ⟨y, -, h5⟩ := (Ultrafilter.finite_biUnion_mem_iff ht).mp h3
  refine ⟨Metric.ball y (ε / 2), h5, fun a ha b hb => ?_⟩
  have := dist_triangle_right a b y
  simp only [Metric.mem_ball] at ha hb
  linarith

theorem e1_basis {CC : Type} [Field CC] {R q : ℕ} (w : Fin q → Fin R → PowerSeries CC)
    (a : Fin R → Fin q → PowerSeries CC)
    (e : ∀ k, (Pi.single k X : Fin R → PowerSeries CC) = ∑ j, a k j • w j) :
    ∃ σ : Fin R → Fin q, (Matrix.of fun k => w (σ k)).det ≠ 0 := by
  have hdet : Matrix.detRowAlternating (fun k : Fin R => (Pi.single k X : Fin R → PowerSeries CC)) ≠ 0 := by
    have : (fun k : Fin R => (Pi.single k X : Fin R → PowerSeries CC)) = Matrix.diagonal fun _ => X := by
      ext k i : 2
      simp [Pi.single_apply, Matrix.diagonal_apply, eq_comm]
    rw [this]
    show Matrix.det _ ≠ 0
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero
  rw [funext e, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  rw [MultilinearMap.map_smul_univ] at hσ
  exact ⟨σ, right_ne_zero_of_smul hσ⟩

theorem continuous_padicInt_to_padicComplex {p : ℕ} [Fact p.Prime] : Continuous (GaussFieldAbelConverse.zc p) :=
  (AddMonoidHomClass.isometry_of_norm _ W71.Fn.norm_zc_eq).continuous

theorem e1_main (p : ℕ) [Fact p.Prime] : E1_Cut p := by
  classical
  intro CC _ _ _ _ _ io h R β T hio hβ hT ⟨C0, hC0, hC⟩ hG
  have hc := e1_cl hio hβ
  obtain ⟨hops, -, -, hes, -⟩ := W71.Fn.fn_fun CC io h β hio hβ
  have hm : ∀ r, 0 < r → ∀ f, IsHolomorphicOverRadius β r f → ∀ r', 0 < r' → r' ≤ r → IsHolomorphicOverRadius β r' f :=
    fun r hr f hf => (hops r hr f f hf hf).2.2.2
  choose ρ hρ ρ0 ρt ρg using fun n : ℕ => (W71.Fn.fn_ind CC io h β hio hβ).1 n
  choose r hr q w x hw ha using fun n : ℕ => hG (ρ n)
  have r0 : ∀ n, 0 < r n := fun n => (ρ0 n).trans_le (hr n)
  choose a2 ha2 e2 using fun n k => (ha n k).2
  choose σ hσ using fun n => e1_basis (w n) (a2 n) (e2 n)
  have near : ∀ n m, ρ n ≤ ρ m → ∀ j, w m j ≠ 0 → ∃ i a, ρ n * ‖x m j - x n (σ n i) - β a‖ ≤ expConvergenceRadius p :=
    fun n m hnm j hj => e1_eig_near (T := T) hio hβ (ρ0 n) (ρt n) (ρg n) (hσ n)
      (fun i r' => ⟨hm _ (r0 n) _ ((hw n _).1 r') _ (ρ0 n) (hr n), (hw n _).2 r'⟩) hj
      fun r' => ⟨hm _ (r0 m) _ ((hw m _).1 r') _ (ρ0 n) (hnm.trans (hr m)), (hw m _).2 r'⟩
  have w0 : ∀ n i, w n (σ n i) ≠ 0 := fun n i h0 => hσ n (det_eq_zero_of_row_eq_zero i fun j => congrFun h0 j)
  have hio' : Continuous io := (AddMonoidHomClass.isometry_of_norm io hio).continuous
  have bc : Continuous β := by
    rw [funext hβ]
    exact continuous_finsetSum _ fun i _ => (hio'.comp (continuous_padicInt_to_padicComplex.comp (continuous_apply i))).mul continuous_const
  have small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, 0 ≤ z → ρ n * z ≤ expConvergenceRadius p → z < ε := fun ε hε => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (expConvergenceRadius p / ε)] with n hn z hz h1
    by_contra h2
    have h3 := (div_lt_iff₀ hε).mp (hn.trans_le (hρ n))
    have h4 := mul_le_mul_of_nonneg_left (not_lt.mp h2) (ρ0 n).le
    linarith
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  choose l hl using fun i : Fin R => e1_lim (hyperfilter ℕ) (fun m => x m (σ m i)) fun ε hε => by
    obtain ⟨n, hn⟩ := (small ε hε).exists
    refine ⟨Set.range fun z : Fin R × (Fin h → ℤ_[p]) => x n (σ n z.1) + β z.2, isCompact_range
      (((continuous_of_discreteTopology (f := fun i => x n (σ n i))).comp continuous_fst).add
        (bc.comp continuous_snd)), hU ?_⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (ρ n)] with m hm'
    obtain ⟨i', a, h1⟩ := near n m (hm'.trans (hρ m)) _ (w0 m i)
    refine ⟨_, ⟨(i', a), rfl⟩, ?_⟩
    rw [dist_eq_norm, ← sub_sub]
    exact hn _ (norm_nonneg _) h1
  refine gluing_of_discFunctionProperties W71.Fn.fn_fun CC io h R β T C0 (insert 0 (Finset.univ.image l)) hio hβ
    (fun i j => ⟨hT i j, hC0 i j⟩) hC fun r1 => ?_
  have om0 : 0 < expConvergenceRadius p := by
    obtain ⟨Ξ, -, hΞ, -⟩ := (W71.Fn.fn_ind CC io h β hio hβ).2 _ (ρ0 0) (ρt 0) (ρg 0)
    obtain ⟨ξ, hξ, -⟩ := hΞ 0
    exact lt_of_le_of_lt (mul_nonneg (ρ0 0).le (norm_nonneg _)) hξ.2
  set s := max r1 1 with hs
  have s0 : 0 < s := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hε : 0 < expConvergenceRadius p / s := div_pos om0 s0
  have ev : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∀ i, dist (x m (σ m i)) (l i) < expConvergenceRadius p / s :=
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hl i) _ hε
  obtain ⟨m, ⟨h1, h2⟩, h3⟩ := ((ev.and (hU (small _ hε))).and
    (hU (tendsto_natCast_atTop_atTop.eventually_ge_atTop s))).exists
  have sm : s ≤ r m := (h3.trans (hρ m)).trans (hr m)
  have adj : ∀ j, ∃ y ∈ insert 0 (Finset.univ.image l), (w m j = 0 ∨ (IsHolomorphicOverRadius β s (es (x m j - y)) ∧
      IsHolomorphicOverRadius β s (es (y - x m j)))) := fun j => by
    by_cases hj : w m j = 0
    · exact ⟨0, by simp, Or.inl hj⟩
    obtain ⟨i, a, h4⟩ := near m m le_rfl j hj
    have h5 : ‖x m j - l i - β a‖ < expConvergenceRadius p / s := by
      rw [show x m j - l i - β a = (x m j - x m (σ m i) - β a) + (x m (σ m i) - l i) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (h2 _ (norm_nonneg _) h4) (by rw [← dist_eq_norm]; exact h1 i))
    have h6 : s * ‖x m j - l i - β a‖ < expConvergenceRadius p := by rwa [lt_div_iff₀ s0, mul_comm] at h5
    refine ⟨l i, by simp, Or.inr ⟨?_, ?_⟩⟩
    · rw [show x m j - l i = β a + (x m j - l i - β a) by ring, expSeries_add₅]
      exact (holomorphicOnRadiusSubring hc s s0).mul_mem (eigensection_holR_es s a) (holR_poly hc.zero s _ (hes s _ s0 h6))
    · rw [show l i - x m j = β (-a) + -(x m j - l i - β a) by rw [hc.neg]; ring, expSeries_add₅]
      exact (holomorphicOnRadiusSubring hc s s0).mul_mem (eigensection_holR_es s _) (holR_poly hc.zero s _ (hes s _ s0 (by rwa [norm_neg])))
  choose y hy hy' using adj
  refine ⟨s, le_max_left _ _, fun v hv => ?_⟩
  obtain ⟨a, ha', ea⟩ : ∃ a : Fin (q m) → PowerSeries CC, (∀ j, IsHolomorphicOverRadius β (r m) (a j)) ∧ v = ∑ j, a j • w m j := by
    obtain ⟨k, rfl | rfl⟩ := hv
    exacts [(ha m k).1, (ha m k).2]
  refine ⟨q m, fun j => if w m j = 0 then 0 else a j * es (x m j - y j), y, fun j => es (y j - x m j) • w m j,
    fun j => ⟨?_, hy j, fun i => ⟨?_, ?_⟩⟩, ea.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  · beta_reduce
    split_ifs with hj
    · exact (holomorphicOnRadiusSubring hc s s0).zero_mem
    · exact (holomorphicOnRadiusSubring hc s s0).mul_mem (hm _ (r0 m) _ (ha' j) _ s0 sm) ((hy' j).resolve_left hj).1
  · rcases hy' j with hj | hj
    · beta_reduce
      rw [hj, smul_zero]
      exact (holomorphicOnRadiusSubring hc s s0).zero_mem
    · exact (holomorphicOnRadiusSubring hc s s0).mul_mem hj.2 (hm _ (r0 m) _ ((hw m j).1 i) _ s0 sm)
  · rw [thetaOperator_smul₂, (hw m j).2, eigensection_derivative_es]
    simp only [Pi.smul_apply, smul_eq_mul, map_sub]
    ring
  · beta_reduce
    split_ifs with hj
    · simp [hj]
    · rw [smul_smul, mul_assoc, ← expSeries_add₅, sub_add_sub_cancel, sub_self, expSeries_zero₅, mul_one]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
