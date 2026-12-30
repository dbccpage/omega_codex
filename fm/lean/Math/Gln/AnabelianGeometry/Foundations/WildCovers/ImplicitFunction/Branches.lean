import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.AnalyticZero
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.TateSeriesStatement

open Filter Topology

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

theorem exists_branch_unique_simple_zero (hT : PowerSeriesIsTateSeriesOnPolydisc) {h : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {a : ℕ → (Fin h → ℂ_[q])} (ha : Tendsto (fun n => ‖a n‖ * ρ ^ n) atTop (𝓝 0))
    (e : Fin h → ℂ_[q]) (t0 : ℂ_[q]) (ht0 : ‖t0‖ ≤ ρ) (hz0 : e ⬝ᵥ L6_ev a t0 = 0)
    (hd0 : e ⬝ᵥ L6_ev (VectorSeriesDerivative a) t0 ≠ 0)
    (hu : ∀ t : ℂ_[q], ‖t‖ ≤ ρ → e ⬝ᵥ L6_ev a t = 0 → t = t0) :
    ∃ ε1 : ℝ, 0 < ε1 ∧ ∃ z : (Fin h → ℂ_[q]) → ℂ_[q], ∀ ε : ℝ, 0 < ε → ε ≤ ε1 →
      L6_Tate e ε z ∧ ∀ om : Fin h → ℂ_[q], (∀ j, ‖om j - e j‖ ≤ ε) →
        ‖z om‖ ≤ ρ ∧ om ⬝ᵥ L6_ev a (z om) = 0 ∧ om ⬝ᵥ L6_ev (VectorSeriesDerivative a) (z om) ≠ 0 ∧
        ∀ t : ℂ_[q], ‖t‖ ≤ ρ → om ⬝ᵥ L6_ev a t = 0 → t = z om := by
  set c : (Fin h → ℂ_[q]) → ℕ → ℂ_[q] := fun om k => om ⬝ᵥ ReexpandedVectorCoeff a t0 k with hc
  have hS : ∀ om (t : ℂ_[q]), ‖t‖ ≤ ρ → om ⬝ᵥ L6_ev a t = ∑' k, c om k * (t - t0) ^ k :=
    fun om t ht => (hasSum_dotProduct_reexpandedVectorCoeff hρ ha ht0 ht om).tsum_eq.symm
  have hSd : ∀ om (t : ℂ_[q]), ‖t‖ ≤ ρ → om ⬝ᵥ L6_ev (VectorSeriesDerivative a) t =
      ∑' k, ((k + 1 : ℕ) : ℂ_[q]) * c om (k + 1) * (t - t0) ^ k :=
    fun om t ht => (hasSum_der hρ ha ht0 ht om).tsum_eq.symm
  have hsub : ∀ t : ℂ_[q], ‖t‖ ≤ ρ → ‖t - t0‖ ≤ ρ := fun t ht => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht (by rwa [norm_neg]))
  have hadd : ∀ s : ℂ_[q], ‖s‖ ≤ ρ → ‖t0 + s‖ ≤ ρ := fun s hs =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ht0 hs)
  have hce0 : c e 0 = 0 := by
    have h1 : HasSum (fun k => c e k * (t0 - t0) ^ k) (e ⬝ᵥ L6_ev a t0) :=
      hasSum_dotProduct_reexpandedVectorCoeff hρ ha ht0 ht0 e
    have h2 : HasSum (fun k => c e k * (t0 - t0) ^ k) (c e 0) := by
      rw [sub_self]
      have h3 := hasSum_single (f := fun k => c e k * (0 : ℂ_[q]) ^ k) 0
        fun k hk => mul_eq_zero_of_right _ (zero_pow hk)
      simpa using h3
    rw [h2.unique h1, hz0]
  have hce1 : c e 1 ≠ 0 := by
    have h1 : HasSum (fun k => ((k + 1 : ℕ) : ℂ_[q]) * c e (k + 1) * (t0 - t0) ^ k)
        (e ⬝ᵥ L6_ev (VectorSeriesDerivative a) t0) := hasSum_der hρ ha ht0 ht0 e
    have h2 : HasSum (fun k => ((k + 1 : ℕ) : ℂ_[q]) * c e (k + 1) * (t0 - t0) ^ k) (c e 1) := by
      rw [sub_self]
      have h3 := hasSum_single (f := fun k => ((k + 1 : ℕ) : ℂ_[q]) * c e (k + 1) * (0 : ℂ_[q]) ^ k) 0
        fun k hk => mul_eq_zero_of_right _ (zero_pow hk)
      simpa using h3
    rw [h2.unique h1]; exact hd0
  have hct : ∀ om, Tendsto (fun k => ‖c om k‖ * ρ ^ k) atTop (𝓝 0) :=
    fun om => tendsto_norm_dotProduct_reexpandedVectorCoeff hρ ha ht0 om
  have huniq : ∀ s : ℂ_[q], ‖s‖ ≤ ρ → ∑' k, c e k * s ^ k = 0 → s = 0 := by
    intro s hs h0
    have := hu (t0 + s) (hadd s hs) (by rw [hS e _ (hadd s hs)]; simpa using h0)
    simpa using this
  have hdom := linear_term_dominant_of_unique_zero hρ (hct e) hce1 huniq hce0
  obtain ⟨δ0, hδ0, hδ0b⟩ := exists_gap_below_dominant_linear_term hρ (hct e) hce1 hdom
  obtain ⟨C, hC⟩ := ha.bddAbove_range
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)).trans (hC ⟨0, rfl⟩)
  have hB : ∀ k, ‖ReexpandedVectorCoeff a t0 k‖ * ρ ^ k ≤ C :=
    reexpandedVectorCoeff_le hρ hC0 (fun n => hC ⟨n, rfl⟩) ht0
  set A := ‖c e 1‖ * ρ with hA
  set η := (A - δ0) / 3 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set ε2 := η / (C + 1) with hε2
  have hε20 : 0 < ε2 := div_pos hη0 (by linarith)
  have hpert : ∀ om : Fin h → ℂ_[q], (∀ j, ‖om j - e j‖ ≤ ε2) → ∀ k,
      ‖c om k - c e k‖ * ρ ^ k ≤ η := by
    intro om hom k
    have h1 := norm_dotProduct_sub_dotProduct_le hε20.le hom (ReexpandedVectorCoeff a t0 k)
    calc ‖c om k - c e k‖ * ρ ^ k ≤ ε2 * ‖ReexpandedVectorCoeff a t0 k‖ * ρ ^ k :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hρ.le _)
      _ = ε2 * (‖ReexpandedVectorCoeff a t0 k‖ * ρ ^ k) := by ring
      _ ≤ ε2 * (C + 1) := mul_le_mul_of_nonneg_left ((hB k).trans (by linarith)) hε20.le
      _ = η := by rw [hε2]; field_simp
  have hgood : ∀ om : Fin h → ℂ_[q], (∀ j, ‖om j - e j‖ ≤ ε2) →
      δ0 + η < ‖c om 1‖ * ρ ∧ ∀ k, 2 ≤ k → ‖c om k‖ * ρ ^ k ≤ δ0 + η := by
    intro om hom
    constructor
    · have h1 := hpert om hom 1
      have h2 : ‖c e 1‖ * ρ ≤ ‖c om 1‖ * ρ + ‖c om 1 - c e 1‖ * ρ := by
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ hρ.le
        have := norm_sub_norm_le (c e 1) (c om 1)
        rw [norm_sub_rev (c e 1)] at this
        linarith
      rw [pow_one] at h1
      linarith
    · intro k hk
      have h1 := hpert om hom k
      have h2 : ‖c om k‖ ≤ ‖c e k‖ + ‖c om k - c e k‖ := by
        have := norm_sub_norm_le (c om k) (c e k); linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ.le k)
      rw [add_mul] at h3
      linarith [hδ0b k hk]
  have he1 : e ⬝ᵥ ReexpandedVectorCoeff a t0 1 ≠ 0 := hce1
  obtain ⟨z, hza, hze, hzev⟩ := exists_analytic_zero_of_dotProduct hρ ha ht0 e hz0 he1
  obtain ⟨p, r, hp⟩ := hza
  have hcont : ∀ᶠ om in 𝓝 e, dist (z om) t0 < ρ := by
    have := hp.analyticAt.continuousAt.eventually (Metric.ball_mem_nhds (z e) hρ)
    filter_upwards [this] with om hom
    rw [← hze]; exact hom
  obtain ⟨ε3, hε3, hε3P⟩ := Metric.eventually_nhds_iff.1 (hzev.and hcont)
  obtain ⟨x, hx0, hxr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hx0' : (0 : ℝ) < x := by exact_mod_cast hx0
  refine ⟨min (min ε2 (ε3 / 2)) x, lt_min (lt_min hε20 (by positivity)) hx0', z,
    fun ε hε hεle => ⟨?_, fun om hom => ?_⟩⟩
  · refine hT q h z p e r ε hp hε (lt_of_le_of_lt ?_ hxr)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hεle.trans (min_le_right _ _))
  have hε2' : ε ≤ ε2 := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε3' : ε < ε3 := lt_of_le_of_lt (hεle.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (by linarith)
  have hom2 : ∀ j, ‖om j - e j‖ ≤ ε2 := fun j => (hom j).trans hε2'
  have hdist : dist om e < ε3 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hε.le).2 fun j => by simpa using hom j) hε3'
  obtain ⟨hzero, hzd⟩ := hε3P hdist
  rw [dist_eq_norm] at hzd
  have hzρ : ‖z om‖ ≤ ρ := by
    have : z om = t0 + (z om - t0) := by ring
    rw [this]; exact hadd _ hzd.le
  obtain ⟨hg1, hg2⟩ := hgood om hom2
  refine ⟨hzρ, hzero, ?_, ?_⟩
  · rw [hSd om _ hzρ]
    exact deriv_tsum_ne_zero_of_linear_term_dominant hρ (hct om) hg1 hg2 (hsub _ hzρ)
  · intro t ht ht0'
    have h1 := hS om t ht
    have h2 := hS om (z om) hzρ
    have := eq_of_tsum_eq_of_linear_term_dominant hρ (hct om) hg1 hg2 (hsub t ht) (hsub _ hzρ)
      (by rw [← h1, ← h2, ht0', hzero])
    simpa using this


theorem branch_implicit_function_of_tateSeries (hT : PowerSeriesIsTateSeriesOnPolydisc) : BranchImplicitFunctionOnDisc := by
  intro q _ h d ρ v e0 hρ hv hZ
  have hb : ∀ i, ∃ ε1 : ℝ, 0 < ε1 ∧ ∃ z : (Fin h → ℂ_[q]) → ℂ_[q], ∀ ε : ℝ, 0 < ε → ε ≤ ε1 →
      L6_Tate (fun j => PadicIntToPadicComplex₇ (e0 j)) ε z ∧ ∀ om : Fin h → ℂ_[q],
        (∀ j, ‖om j - PadicIntToPadicComplex₇ (e0 j)‖ ≤ ε) →
        ‖z om‖ ≤ ρ ∧ om ⬝ᵥ L6_ev (v i) (z om) = 0 ∧ om ⬝ᵥ L6_ev (VectorSeriesDerivative (v i)) (z om) ≠ 0 ∧
        ∀ t : ℂ_[q], ‖t‖ ≤ ρ → om ⬝ᵥ L6_ev (v i) t = 0 → t = z om := by
    intro i
    obtain ⟨t0, ht0, hz0, hd0, hu⟩ := hZ i
    exact exists_branch_unique_simple_zero hT hρ (hv i) _ t0 ht0 hz0 hd0 hu
  choose ε1 hε1 z hz using hb
  set S : Finset ℝ := insert 1 (Finset.univ.image ε1) with hS
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  set ε := S.min' hSne with hε
  have hε0 : 0 < ε := by
    rw [hε, Finset.lt_min'_iff]
    intro y hy
    rw [hS, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨i, -, rfl⟩
    · exact one_pos
    · exact hε1 i
  have hε1' : ε ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hεi : ∀ i, ε ≤ ε1 i := fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  refine ⟨ε, hε0, hε1', z, fun i => (hz i ε hε0 (hεi i)).1, fun i om hom => ?_⟩
  exact (hz i ε hε0 (hεi i)).2 om hom

end Y
end PadicSections
