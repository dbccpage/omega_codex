import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.PowerSeriesEvaluation

noncomputable section
namespace ProPGrothendieck.IR
open Filter Topology MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime] {I : Type}
theorem norm_map_X_lt_one₂ (e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) (c : Continuous e) (i : I) : ‖e (X i)‖ < 1 := by
  have := (c.tendsto 0).comp (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (f := (X i : MvPowerSeries I ℤ_[p])) (by simp))
  rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one]
  simpa [Function.comp_def] using this
theorem map_eq_of_coeff_eq_zero_of_eq_on_other_X [Finite I] {e e' : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (c' : Continuous e') {i : I} (h : ∀ l ≠ i, e (X l) = e' (X l)) (f : MvPowerSeries I ℤ_[p])
    (z : ∀ d, d i ≠ 0 → coeff d f = 0) : e f = e' f := by
  have := Fintype.ofFinite I
  obtain ⟨a, ca, ha, s⟩ := exists_continuous_eval_hasSum _ (norm_map_X_lt_one₂ e c)
  obtain ⟨b, cb, hb, t⟩ := exists_continuous_eval_hasSum _ (norm_map_X_lt_one₂ e' c')
  obtain rfl := continuous_eval_mvPowerSeries_ext ca c ha
  obtain rfl := continuous_eval_mvPowerSeries_ext cb c' hb
  refine (s f).unique (Eq.subst (motive := (HasSum · _)) (funext fun d => ?_) (t f))
  by_cases q : d i = 0
  · congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases r : l = i
    · rw [r, q, pow_zero, pow_zero]
    · rw [h l r]
  · simp [z d q]
theorem exists_hasSum_mul_X_pow (g : MvPowerSeries I ℤ_[p]) (i : I) : ∃ f : ℕ → MvPowerSeries I ℤ_[p], (∀ j d, d i ≠ 0 → coeff d (f j) = 0) ∧ HasSum (fun j => f j * X i ^ j) g := by
  classical
  let f : ℕ → MvPowerSeries I ℤ_[p] := fun j d => if d i = 0 then coeff (d + .single i j) g else 0
  have hf j d : coeff d (f j) = if d i = 0 then coeff (d + .single i j) g else 0 := rfl
  refine ⟨f, fun j d h => by rw [hf, if_neg h], WithPiTopology.hasSum_iff_hasSum_coeff.2 fun d => ?_⟩
  simp only [X_pow_eq, coeff_mul_monomial, hf, mul_one, Finsupp.single_le_iff, Finsupp.tsub_apply, Finsupp.single_eq_same]
  convert hasSum_single (d i) fun j h => ?_
  · rw [if_pos le_rfl, if_pos (Nat.sub_self _), tsub_add_cancel_of_le (Finsupp.single_le_iff.2 le_rfl)]
  · split_ifs <;> first | rfl | omega
theorem eventually_ne_zero_of_norm_tendsto_one [Finite I] (g : MvPowerSeries I ℤ_[p]) {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (h : e g ≠ 0) (i : I) (a : ℕ → MvPowerSeries I ℤ_[p] →+* ℂ_[p])
    (ca : ∀ k, Continuous (a k)) (ha : ∀ k, ∀ l ≠ i, a k (X l) = e (X l)) (t : Tendsto (fun k => ‖a k (X i)‖) atTop (𝓝 1)) : ∀ᶠ k in atTop, a k g ≠ 0 := by
  by_contra n
  obtain ⟨φ, m, hφ⟩ := extraction_of_frequently_atTop (not_eventually.1 n)
  obtain ⟨f, z, s⟩ := exists_hasSum_mul_X_pow g i
  have : CompactSpace (MvPowerSeries I ℤ_[p]) := Pi.compactSpace
  have o := coeff_eq_zero_of_hasSum_zero_of_compact₂ (z := fun k => a (φ k) (X i)) (fun k => norm_map_X_lt_one₂ _ (ca _) i) (t.comp m.tendsto_atTop) (isCompact_range c) (fun j => e (f j)) (fun j => ⟨_, rfl⟩) fun k => by
    simpa [Function.comp_def, not_not.1 (hφ k), fun j => map_eq_of_coeff_eq_zero_of_eq_on_other_X (ca (φ k)) c (ha _) (f j) (z j)] using s.map _ (ca (φ k))
  have o' j : e (f j) = 0 := congrFun o j
  exact h ((s.map _ c).unique (by simp [Function.comp_def, o']))
theorem torsionPointsOffHypersurfaceGenerate_holds : TorsionPointsOffHypersurfaceGenerate := by
  intro p hp I _ g g0
  classical
  have := Fintype.ofFinite I
  obtain ⟨e, c, ⟨m, hm⟩, eg⟩ : ∃ e : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous e ∧ (∃ n : ℕ, ∀ i, (1 + e (X i)) ^ p ^ n = 1) ∧ e g ≠ 0 := by
    by_contra! n
    refine g0 (MvPowerSeries.ext fun d => ?_)
    have := seriesVanishingAtTorsionPoints_holds p I Unit (fun _ => g) 1 (fun e c h => by simpa using n e c h) d
    simpa [← norm_eq_zero (E := ℂ_[p]), SenTheoryCharts.norm_zC₂] using this
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  choose μ hμ using fun k => HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (k + 1))
  have h1 k : ‖μ k - 1‖ < 1 := by
    rw [SurfaceGroupOuterActions.C.norm_primitiveRoot_sub_one₂ (hμ k)]
    exact Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos (by simp) (mul_pos (by positivity) (sub_pos.2 p1)))
  have h2 : Tendsto (‖μ · - 1‖) atTop (𝓝 1) := by
    simp only [SurfaceGroupOuterActions.C.norm_primitiveRoot_sub_one₂ (hμ _)]
    simpa using (tendsto_const_nhds (x := (p : ℝ))).rpow (((tendsto_pow_atTop_atTop_of_one_lt p1).atTop_mul_const (sub_pos.2 p1)).const_div_atTop (-1)) (.inl (by positivity))
  have n1 i : ‖1 + e (X i)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_pos hp.out.pos m).ne').1 (by rw [← norm_pow, hm, norm_one])
  have n2 i k : ‖(1 + e (X i)) * (μ k - 1)‖ = ‖μ k - 1‖ := by rw [norm_mul, n1, one_mul]
  choose a ca ha _ using fun i k => exists_continuous_eval_hasSum (Function.update (fun l => e (X l)) i ((1 + e (X i)) * (μ k - 1) + e (X i))) fun l => by
    rcases eq_or_ne l i with rfl | r
    · rw [Function.update_self]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (n2 l k ▸ h1 k) (norm_map_X_lt_one₂ e c l))
    · rw [Function.update_of_ne r]
      exact norm_map_X_lt_one₂ e c l
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_ne_zero_of_norm_tendsto_one g c eg i (a i) (ca i) (fun k l r => by rw [ha, Function.update_of_ne r]) (h2.congr' ((h2.eventually_const_lt (norm_map_X_lt_one₂ e c i)).mono fun k r => by
    simp only [ha, Function.update_self]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [n2]; exact r.ne'), n2, max_eq_left r.le])))
  refine eventually_atTop.2 ⟨N + m + 1, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let w : I → rootsOfUnity (p ^ (k + 1)) ℂ_[p] := fun i => rootsOfUnity.mkOfPowEq (1 + e (X i)) (by
    obtain ⟨r, hr⟩ := pow_dvd_pow p (show m ≤ k + 1 by omega)
    rw [hr, pow_mul, hm, one_pow])
  let ζ : rootsOfUnity (p ^ (k + 1)) ℂ_[p] := rootsOfUnity.mkOfPowEq _ (hμ k).pow_eq_one
  refine (Subgroup.eq_top_iff' _).2 fun x => Subgroup.pi_mem_of_mulSingle_mem x fun i => ?_
  obtain ⟨j, -, hj⟩ := (hμ k).eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).1 (x i).2)
  rw [show x i = ζ ^ j from Subtype.ext (Units.ext (by simpa [ζ] using hj.symm)), Pi.mulSingle_pow]
  refine pow_mem ((mul_mem_cancel_left (x := w) (Subgroup.subset_closure ?_)).1 (Subgroup.subset_closure ?_)) j
  · exact ⟨e, c, fun l => by simp [w], eg⟩
  refine ⟨a i k, ca i k, fun l => ?_, hN k (by omega) i⟩
  rcases eq_or_ne l i with rfl | r
  · simp [ha, w, ζ]
    ring
  · simp [ha, w, r]
end ProPGrothendieck.IR
