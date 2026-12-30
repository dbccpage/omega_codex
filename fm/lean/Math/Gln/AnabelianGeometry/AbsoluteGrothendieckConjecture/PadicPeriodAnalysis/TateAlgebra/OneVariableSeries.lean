import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries Filter Topology

noncomputable section

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem coeff_fin_one_eq_apply (φ : MvPowerSeries (Fin 1) F) (t : Fin 1 →₀ ℕ) :
    coeff t φ = φ t := rfl

theorem fin_one_prod_one_pow (t : Fin 1 →₀ ℕ) : t.prod ((fun _ : Fin 1 => (1 : ℝ)) · ^ ·) = 1 := by
  simp [Finsupp.prod]

theorem isRestricted_one_iff_tendsto_norm_coeff (φ : MvPowerSeries (Fin 1) F) :
    MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ)) φ ↔
      Tendsto (fun t => ‖coeff t φ‖) cofinite (𝓝 0) := by
  simp only [MvPowerSeries.IsRestricted, fin_one_prod_one_pow, mul_one]

theorem finsupp_fin_one_eq_single₃ (t : Fin 1 →₀ ℕ) : t = Finsupp.single 0 (t 0) := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  simp

theorem finite_lt (N : ℕ) : {t : Fin 1 →₀ ℕ | t 0 < N}.Finite := by
  have : {t : Fin 1 →₀ ℕ | t 0 < N} ⊆ (fun n => Finsupp.single (0 : Fin 1) n) '' (Set.Iio N) :=
    fun t ht => ⟨t 0, ht, (finsupp_fin_one_eq_single₃ t).symm⟩
  exact ((Set.finite_Iio N).image _).subset this

theorem restr_of_low {φ : MvPowerSeries (Fin 1) F} {N : ℕ}
    (h : ∀ t, N ≤ t 0 → coeff t φ = 0) :
    φ ∈ polyradiusTateAlgebra F 1 (fun _ => 1) := by
  show MvPowerSeries.IsRestricted _ φ
  rw [isRestricted_one_iff_tendsto_norm_coeff]
  refine tendsto_nhds_of_eventually_eq (Filter.eventually_cofinite.mpr ?_)
  refine (finite_lt N).subset fun t ht => ?_
  by_contra h'
  exact ht (by simp [h t (not_lt.mp h')])

theorem exists_norm_coeff_lt_of_mem_tateAlgebra {φ : MvPowerSeries (Fin 1) F}
    (hφ : φ ∈ polyradiusTateAlgebra F 1 (fun _ => 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ t : Fin 1 →₀ ℕ, N ≤ t 0 → ‖coeff t φ‖ < ε := by
  have h1 : {t | ¬ ‖coeff t φ‖ < ε}.Finite :=
    Filter.eventually_cofinite.mp (((isRestricted_one_iff_tendsto_norm_coeff φ).mp hφ).eventually (gt_mem_nhds hε))
  refine ⟨h1.toFinset.sup (fun t => t 0) + 1, fun t ht => ?_⟩
  by_contra h'
  have hmem : t ∈ h1.toFinset := by simpa using h'
  have := Finset.le_sup (f := fun t : Fin 1 →₀ ℕ => t 0) hmem
  omega

theorem ultrametric_norm_tsum_le {a : ℕ → F} (hs : Summable a) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ‖a k‖ ≤ C) : ‖∑' k, a k‖ ≤ C :=
  le_of_tendsto' hs.hasSum.tendsto_sum_nat.norm fun _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun k _ => h k

theorem summable_of_norm_le_mul_geometric [CompleteSpace F] {a : ℕ → F} {b δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : ∀ k, ‖a k‖ ≤ b * δ ^ k) : Summable a :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hδ0 hδ1).mul_left b) h

def coeffwiseTsum (Q : ℕ → MvPowerSeries (Fin 1) F) : MvPowerSeries (Fin 1) F :=
  fun t => ∑' k, coeff t (Q k)

theorem coeff_coeffwiseTsum (Q : ℕ → MvPowerSeries (Fin 1) F) (t : Fin 1 →₀ ℕ) :
    coeff t (coeffwiseTsum Q) = ∑' k, coeff t (Q k) := rfl

theorem coeffwiseTsum_hasSum [CompleteSpace F] {Q : ℕ → MvPowerSeries (Fin 1) F} {b δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hQ : ∀ k t, ‖coeff t (Q k)‖ ≤ b * δ ^ k) (t : Fin 1 →₀ ℕ) :
    HasSum (fun k => coeff t (Q k)) (coeff t (coeffwiseTsum Q)) :=
  (summable_of_norm_le_mul_geometric hδ0 hδ1 (fun k => hQ k t)).hasSum

theorem coeffwiseTsum_mem [CompleteSpace F] {Q : ℕ → MvPowerSeries (Fin 1) F} {b δ : ℝ}
    (hb : 0 ≤ b) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hQ : ∀ k t, ‖coeff t (Q k)‖ ≤ b * δ ^ k)
    (hT : ∀ k, Q k ∈ polyradiusTateAlgebra F 1 (fun _ => 1)) :
    coeffwiseTsum Q ∈ polyradiusTateAlgebra F 1 (fun _ => 1) := by
  show MvPowerSeries.IsRestricted _ _
  rw [isRestricted_one_iff_tendsto_norm_coeff, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hgeo : Tendsto (fun K : ℕ => b * δ ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0 hδ1).const_mul b
  obtain ⟨K, hK⟩ := (hgeo.eventually (gt_mem_nhds hε2)).exists
  have hfin : ∀ᶠ t in cofinite, ∀ k ∈ Finset.range K, ‖coeff t (Q k)‖ < ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact ((isRestricted_one_iff_tendsto_norm_coeff (Q k)).mp (hT k)).eventually (gt_mem_nhds hε2)
  filter_upwards [hfin] with t ht
  have hall : ∀ k, ‖coeff t (Q k)‖ ≤ ε / 2 := by
    intro k
    by_cases hk : k < K
    · exact (ht k (Finset.mem_range.mpr hk)).le
    · refine (hQ k t).trans (le_trans ?_ hK.le)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0 hδ1.le (not_lt.mp hk)) hb
  have := ultrametric_norm_tsum_le (summable_of_norm_le_mul_geometric hδ0 hδ1 (fun k => hQ k t)) hε2.le hall
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), coeff_coeffwiseTsum]
  linarith

theorem hasSum_coeff_mul_right {Q : ℕ → MvPowerSeries (Fin 1) F} {S h : MvPowerSeries (Fin 1) F}
    (hQ : ∀ t, HasSum (fun k => coeff t (Q k)) (coeff t S)) (t : Fin 1 →₀ ℕ) :
    HasSum (fun k => coeff t (Q k * h)) (coeff t (S * h)) := by
  classical
  simp only [MvPowerSeries.coeff_mul]
  exact hasSum_sum fun p _ => (hQ p.1).mul_right (coeff p.2 h)

theorem eq_of_hasSum_telescope {a : ℕ → F} {x : F} (hx : HasSum (fun k => a k - a (k + 1)) x)
    (ha : Tendsto a atTop (𝓝 0)) : x = a 0 := by
  have h1 := hx.tendsto_sum_nat
  have h2 : Tendsto (fun K => ∑ k ∈ Finset.range K, (a k - a (k + 1))) atTop (𝓝 (a 0 - 0)) := by
    simp_rw [Finset.sum_range_sub']
    exact tendsto_const_nhds.sub ha
  rw [sub_zero] at h2
  exact tendsto_nhds_unique h1 h2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
