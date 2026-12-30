import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Runge.Cauchy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionTameTwist
open Filter Topology ArtinAllFields.EF.An

theorem lead_line {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℚ_[p] C]
    [IsUltrametricDist C] [CompleteSpace C] {r z₀ : C} (hr : r ≠ 0) {h : C → C} {P : ℕ → Polynomial C}
    (u : TendstoUniformlyOn (fun j z => (P j).eval z) h atTop (Metric.closedBall 0 ‖r‖)) (h₀ : ‖z₀‖ ≤ ‖r‖)
    (hz : ∃ᶠ z in 𝓝[≠] z₀, h z = 0) : ∀ z, ‖z‖ ≤ ‖r‖ → h z = 0 := by
  let Q : ℕ → Polynomial C := fun j => (P j).comp (Polynomial.C r * Polynomial.X + Polynomial.C z₀)
  have hQ : ∀ j x, (Q j).eval x = (P j).eval (r * x + z₀) := fun j x => by simp [Q]
  have mem : ∀ x : C, ‖x‖ ≤ 1 → r * x + z₀ ∈ Metric.closedBall (0 : C) ‖r‖ := fun x le => by
    rw [mem_closedBall_zero_iff]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) le) h₀)
  have hs : ∀ (q : Polynomial C) (x : C), HasSum (fun n => x ^ n • q.coeff n) (q.eval x) := fun q x => by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (f := fun n => x ^ n • q.coeff n) (s := q.support)
      (fun n hn => by simp [Polynomial.notMem_support_iff.1 hn])
    simpa [mul_comm] using this
  have est : ∀ (q : Polynomial C) (M : ℝ), (∀ x : C, ‖x‖ ≤ 1 → ‖q.eval x‖ ≤ M) → ∀ n, ‖q.coeff n‖ ≤ M := fun q M le =>
    Runge.cauchy p (f := fun x => q.eval (algebraMap (PadicAlgCl p) C x)) (fun x _ => hs q _)
      fun x e => le _ (by rw [norm_algebraMap', e])
  have cc : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ᶠ i in atTop, ∀ n, ‖(Q j).coeff n - (Q i).coeff n‖ ≤ ε := fun ε e => by
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 u.uniformCauchySeqOn ε e
    filter_upwards [eventually_ge_atTop N] with j hj
    filter_upwards [eventually_ge_atTop N] with i hi n
    rw [← Polynomial.coeff_sub]
    refine est _ _ (fun x le => ?_) n
    rw [Polynomial.eval_sub, hQ, hQ, ← dist_eq_norm]
    exact (hN j hj i hi _ (mem x le)).le
  have ex : ∀ n, ∃ b, Tendsto (fun j => (Q j).coeff n) atTop (𝓝 b) := fun n => cauchySeq_tendsto_of_complete <| by
    refine Metric.cauchySeq_iff.2 fun ε e => ?_
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 u.uniformCauchySeqOn (ε / 2) (half_pos e)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, ← Polynomial.coeff_sub]
    refine (est _ _ (fun x le => ?_) n).trans_lt (half_lt_self e)
    rw [Polynomial.eval_sub, hQ, hQ, ← dist_eq_norm]
    exact (hN i hi j hj _ (mem x le)).le
  choose b hb using ex
  have uni : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ n, ‖(Q j).coeff n - b n‖ ≤ ε := fun ε e =>
    (cc ε e).mono fun j hj n => le_of_tendsto ((tendsto_const_nhds.sub (hb n)).norm) (hj.mono fun i hi => hi n)
  have bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖b n‖ ≤ M := by
    obtain ⟨j, hj⟩ := (uni 1 one_pos).exists
    refine ⟨max 1 (∑ n ∈ (Q j).support, ‖(Q j).coeff n‖), zero_le_one.trans (le_max_left _ _), fun n => ?_⟩
    have h1 : b n = (Q j).coeff n + -((Q j).coeff n - b n) := by ring
    rw [h1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((norm_neg _).trans_le ((hj n).trans (le_max_left _ _))))
    by_cases m : n ∈ (Q j).support
    · exact (Finset.single_le_sum (f := fun n => ‖(Q j).coeff n‖) (fun i _ => norm_nonneg _) m).trans (le_max_right _ _)
    · rw [Polynomial.notMem_support_iff.1 m, norm_zero]; exact zero_le_one.trans (le_max_left _ _)
  obtain ⟨M, M0, hM⟩ := bd
  have ser : ∀ x : C, ‖x‖ < 1 → HasSum (fun n => x ^ n • b n) (h (r * x + z₀)) := fun x lt => by
    have sm : Summable fun n => x ^ n • b n := ((summable_geometric_of_lt_one (norm_nonneg _) lt).mul_right M).of_norm_bounded fun n => by
      rw [norm_smul, norm_pow]; exact mul_le_mul_of_nonneg_left (hM n) (by positivity)
    refine sm.hasSum_iff.2 (tendsto_nhds_unique ?_ (u.tendsto_at (mem x lt.le)))
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_
    filter_upwards [uni ε e] with j hj
    rw [mem_closedBall_iff_norm, ← hQ, ← ((hs (Q j) x).sub sm.hasSum).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg e.le fun n => ?_
    rw [← smul_sub, norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) lt.le)).trans (hj n)
  let : NontriviallyNormedField C :=
    { ‹NormedField C› with
      non_trivial := ⟨(p : C)⁻¹, by
        rw [norm_inv, ArtinSoluble.L.Pow.norm_p]
        simpa using (Fact.out : p.Prime).one_lt⟩ }
  have b0 : ∀ n, b n = 0 := by
    let pf : FormalMultilinearSeries C C C := FormalMultilinearSeries.ofScalars C b
    have hp : HasFPowerSeriesOnBall (fun x => h (r * x + z₀)) pf 0 1 := by
      refine ⟨?_, one_pos, fun {y} hy => ?_⟩
      · refine pf.le_radius_of_bound (r := 1) M fun n => ?_
        simpa [pf] using hM n
      · have hy' : ‖y‖ < 1 := by simpa [← ofReal_norm, ENNReal.ofReal_lt_one] using hy
        simpa [pf, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using ser y hy'
    rcases hp.analyticAt.eventually_eq_zero_or_eventually_ne_zero with he | he
    · intro n
      have := congrArg (fun q : FormalMultilinearSeries C C C => q.coeff n) (hp.hasFPowerSeriesAt.eq_zero_of_eventually he)
      rw [FormalMultilinearSeries.coeff_ofScalars] at this
      exact this.trans rfl
    · exfalso
      have hc : Tendsto (fun z : C => r⁻¹ * (z - z₀)) (𝓝[≠] z₀) (𝓝[≠] (0 : C)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
        · exact Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
        · exact mul_ne_zero (inv_ne_zero hr) (sub_ne_zero.2 hz)
      refine hz ((hc.eventually he).mono fun z hne h0 => hne ?_)
      rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul, sub_add_cancel, h0]
  intro z hz'
  have hx : ‖r⁻¹ * (z - z₀)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 hr), sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz' (by rwa [norm_neg]))
  have := u.tendsto_at (mem _ hx)
  rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul, sub_add_cancel] at this
  refine tendsto_nhds_unique this (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_)
  filter_upwards [uni ε e] with j hj
  have e' := hQ j (r⁻¹ * (z - z₀))
  rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul, sub_add_cancel] at e'
  rw [mem_closedBall_zero_iff, ← e', ← (hs (Q j) _).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg e.le fun n => ?_
  rw [norm_smul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (by simpa [b0 n] using hj n)

end ArtinAllFieldsProofs.RetractionTameTwist
