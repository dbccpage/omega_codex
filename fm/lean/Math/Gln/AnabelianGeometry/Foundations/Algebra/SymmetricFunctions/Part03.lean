import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.PadicAnalysis.Strassmann
noncomputable section
open Classical Filter Topology Polynomial
namespace PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
private theorem ser {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] (B : ℕ → K) (hB : Tendsto (fun k => ‖B k‖) atTop (𝓝 0))
    (f : ℕ → K) (hf : ∀ j, f j = ∑ k ∈ Finset.range (j + 1), B k * j.descFactorial k) (h : {j | f j = 0}.Infinite) (j : ℕ) : f j = 0 := by
  let t : K → ℕ × ℕ → K := fun z x => ((descPochhammer ℤ x.2).coeff x.1 : K) * B x.2 * z ^ x.1
  have t0 : ∀ z n k, k < n → t z (n, k) = 0 := fun z n k h => by
    simp [t, coeff_eq_zero_of_natDegree_lt (show (descPochhammer ℤ k).natDegree < n by simpa using h)]
  have hs : ∀ z, ‖z‖ ≤ 1 → Summable (t z) := by
    intro z hz
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hB.eventually_lt_const hε)
    refine ((Set.finite_Iio M).prod (Set.finite_Iio M)).subset ?_
    rintro ⟨n, k⟩ hx
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hx
    have h1 : n ≤ k := by by_contra h; rw [t0 z n k (by omega)] at hx; simp at hx; linarith
    have h2 : k < M := by
      by_contra h
      have a := hM k (by omega)
      have : ‖t z (n, k)‖ ≤ 1 * ‖B k‖ * 1 := by
        simp only [t, norm_mul, norm_pow]
        gcongr
        exacts [IsUltrametricDist.norm_intCast_le_one K _, pow_le_one₀ (norm_nonneg _) hz]
      linarith
    exact ⟨lt_of_le_of_lt h1 h2, h2⟩
  let a : ℕ → K := fun n => ∑' k, t 1 (n, k)
  have ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.1 (hs 1 (by simp)).prod.tendsto_atTop_zero
  have key : ∀ j : ℕ, HasSum (fun n => a n * (j : K) ^ n) (f j) := by
    intro j
    have s := (hs j (IsUltrametricDist.norm_natCast_le_one K j)).hasSum
    have s1 := s.prod_fiberwise (g := fun n => a n * (j : K) ^ n) fun n => by
      simpa [t, a] using ((hs 1 (by simp)).prod_factor n).hasSum.mul_right ((j : K) ^ n)
    have s2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 s).prod_fiberwise (g := fun k => B k * j.descFactorial k) fun k => by
      have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (f := fun n => t j (n, k)) (s := Finset.range (k + 1)) fun n hn => t0 _ _ _ (by simpa using hn)
      convert this using 1
      · rfl
      rw [← descPochhammer_eval_eq_descFactorial K, eval_eq_sum_range, descPochhammer_natDegree, Finset.mul_sum, ← descPochhammer_map (Int.castRingHom K)]
      exact Finset.sum_congr rfl fun n _ => by simp only [t, coeff_map, eq_intCast]; ring
    have s3 := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (f := fun k => B k * j.descFactorial k) (s := Finset.range (j + 1)) fun k hk => by
      rw [Nat.descFactorial_of_lt (by simpa using hk)]; simp
    rw [hf, s3.unique s2]; exact s1
  by_cases h0 : ∃ n, a n ≠ 0
  · refine absurd (((PadicSections.B.StrassmannTheorem.strassmann_finite_zeros a ha h0).preimage (Nat.cast_injective (R := K)).injOn).subset fun j hj => ?_) h
    exact ⟨IsUltrametricDist.norm_natCast_le_one K j, (show f j = 0 from hj) ▸ key j⟩
  · push Not at h0
    exact (key j).unique (by simpa [h0] using hasSum_zero)
private theorem near {r : ℕ} [Fact r.Prime] (g : PadicAlgCl r) (hg : ‖g‖ = 1) (ε : ℝ) (hε : 0 < ε) : ∃ d, 1 ≤ d ∧ ∀ m, ‖g ^ (d * m) - 1‖ ≤ ε := by
  have hi : IsIntegral ℚ_[r] g := Algebra.IsIntegral.isIntegral g
  let V := Subalgebra.toSubmodule (Algebra.adjoin ℚ_[r] {g})
  have : FiniteDimensional ℚ_[r] V := Module.Finite.iff_fg.2 hi.fg_adjoin_singleton
  have := FiniteDimensional.proper ℚ_[r] V
  let u : ℕ → V := fun n => ⟨g ^ n, pow_mem (Algebra.self_mem_adjoin_singleton ℚ_[r] g) n⟩
  obtain ⟨x, -, φ, hφ, hx⟩ := tendsto_subseq_of_bounded (Metric.isBounded_closedBall (x := (0 : V)) (r := 1)) (x := u) fun n => by simp [u, hg]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hx.cauchySeq ε hε
  have h1 : ‖g ^ φ (N + 1) - g ^ φ N‖ < ε := by simpa [u, dist_eq_norm] using hN (N + 1) (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (hφ (Nat.lt_succ_self N))
  rw [hd, add_assoc, pow_add, ← mul_sub_one, norm_mul, norm_pow, hg, one_pow, one_mul] at h1
  refine ⟨d + 1, by omega, fun m => ?_⟩
  induction m with
  | zero => simpa using hε.le
  | succ m ih =>
    rw [show g ^ ((d + 1) * (m + 1)) - 1 = g ^ (d + 1) * (g ^ ((d + 1) * m) - 1) + (g ^ (d + 1) - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ h1.le)
    simpa [hg] using ih
theorem skolem_mahler_lech_padicUnitPowerSumProperty : PadicUnitPowerSumProperty := by
  intro r hr N c ga hg
  have r1 : (1 : ℝ) < r := by exact_mod_cast hr.out.one_lt
  choose d d1 d2 using fun i => near (ga i) (hg i) (((r : ℝ)⁻¹) ^ 2) (by positivity)
  refine ⟨∏ i, d i, Nat.succ_le_of_lt <| Finset.prod_pos fun i _ => d1 i, fun a h j => ?_⟩
  set D := ∏ i, d i
  have hD : ∀ i, ‖ga i ^ D - 1‖ ≤ ((r : ℝ)⁻¹) ^ 2 := fun i => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    rw [show D = _ from hm]; exact d2 i m
  let φ := algebraMap (PadicAlgCl r) ℂ_[r]
  apply φ.injective
  rw [map_zero]
  refine ser (fun k => φ (∑ i, c i * ga i ^ a * ((ga i ^ D - 1) ^ k / k.factorial))) ?_ (fun j => φ (∑ i, c i * ga i ^ (a + D * j))) (fun j => ?_) (by simpa only [map_eq_zero] using h) j
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (r : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ r1)).const_mul (∑ i, ‖c i * ga i ^ a‖) : Tendsto (fun k => (∑ i, ‖c i * ga i ^ a‖) * ((r : ℝ)⁻¹) ^ k) atTop (𝓝 0))
    rw [← PadicComplex.coe_eq, PadicComplex.norm_extends, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hk : ((r : ℝ)⁻¹) ^ k ≤ ‖(k.factorial : PadicAlgCl r)‖ := by
      rw [← map_natCast (algebraMap ℚ_[r] (PadicAlgCl r)), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast k.factorial_ne_zero), Padic.valuation_natCast,
        zpow_neg, zpow_natCast, inv_pow]
      gcongr
      exacts [r1.le, padicValNat_factorial_le r k]
    rw [norm_mul, norm_div, norm_pow]
    gcongr
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hk)]
    calc _ ≤ (((r : ℝ)⁻¹) ^ 2) ^ k := by gcongr; exact hD i
      _ = ((r : ℝ)⁻¹) ^ k * ((r : ℝ)⁻¹) ^ k := by ring
      _ ≤ _ := by gcongr
  · simp only [← map_natCast φ (j.descFactorial _), ← map_mul, ← map_sum]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [pow_add, pow_mul, ← sub_add_cancel (ga i ^ D) 1, add_pow, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (k.factorial : PadicAlgCl r) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    rw [Nat.descFactorial_eq_factorial_mul_choose, one_pow]; push_cast; field_simp
end PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
