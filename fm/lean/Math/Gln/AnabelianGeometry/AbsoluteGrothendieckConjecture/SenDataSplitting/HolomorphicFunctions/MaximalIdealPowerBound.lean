import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.MonomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MaximalIdealGaussNorms

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} {Ξ : Finset (Fin h → ℤ_[p])}

theorem exists_hasBoundedRep_monomial_degree (S : fn_Set io β r Ξ) :
    ∃ K : ℕ, 0 < K ∧ ∀ d : Fin h →₀ ℕ, hasBoundedRep β r Ξ (fn_M β d) ((1 / 2) ^ (d.degree / K)) := by
  obtain ⟨L, hL, hLY⟩ := exists_pow_boundedRepresentation_half S
  refine ⟨h * L + 1, Nat.succ_pos _, fun d => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = d.degree / (h * L + 1) := ⟨_, rfl⟩
  rw [← hm]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0, pow_zero]; exact hasBoundedRep_monomial_one S d
  have h1 : m * (h * L + 1) ≤ d.degree := hm ▸ Nat.div_mul_le_self _ _
  obtain ⟨i, hi⟩ : ∃ i, m * L ≤ d i := by
    by_contra hc
    have h2 : d.degree ≤ h * (m * L) := by
      rw [Finsupp.degree_eq_sum]
      refine (Finset.sum_le_card_nsmul _ _ (m * L) fun i _ => (not_le.mp fun h3 => hc ⟨i, h3⟩).le).trans ?_
      simp
    nlinarith
  exact hasBoundedRep_mono (hasBoundedRep_monomial_coord S hLY d i)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Nat.le_div_iff_mul_le hL).mpr hi))

theorem coeff_onS_eq_finsum (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) (n : ℕ) :
    PowerSeries.coeff n (onS io β f) = ∑ᶠ d, io (MvPowerSeries.coeff d f) * PowerSeries.coeff n (fn_M β d) := by
  have hs : MvPowerSeries.HasSubst fun i : Fin h => es (β (Pi.single i 1)) - 1 :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      show PowerSeries.constantCoeff (es _ - 1) = 0
      rw [map_sub, AbsoluteGrothendieck.W71.Ch.eigensection_constantCoeff_es, map_one, sub_self]
  exact MvPowerSeries.coeff_subst hs (MvPowerSeries.map io f) (Finsupp.single () n)

theorem fn_deg_lim {K : ℕ} (hK : 0 < K) :
    Tendsto (fun d : Fin h →₀ ℕ => ((1 : ℝ) / 2) ^ (d.degree / K)) cofinite (𝓝 0) := by
  refine (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ?_
  refine tendsto_atTop.mpr fun m => eventually_cofinite.mpr ((Finsupp.finite_of_degree_le (m * K)).subset ?_)
  intro d hd
  exact (not_le.mp fun h1 => hd ((Nat.le_div_iff_mul_le hK).mpr h1)).le

theorem hasBoundedRep_onZ [CompleteSpace CC] (hio : ∀ a, ‖io a‖ = ‖a‖) (S : fn_Set io β r Ξ) {K : ℕ} (hK : 0 < K)
    (hM : ∀ d : Fin h →₀ ℕ, hasBoundedRep β r Ξ (fn_M β d) ((1 / 2) ^ (d.degree / K))) (f : padicIntMvPowerSeries p h) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ d, ‖MvPowerSeries.coeff d f‖ * (1 / 2) ^ (d.degree / K) ≤ B) :
    hasBoundedRep β r Ξ (onZ io β f) B := by
  have hn : ∀ d, ‖io (MvPowerSeries.coeff d (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f))‖ = ‖MvPowerSeries.coeff d f‖ :=
    fun d => by rw [hio, MvPowerSeries.coeff_map, norm_zc_eq]
  obtain ⟨G, h1, h2, -⟩ := fn_series S (fun d => io (MvPowerSeries.coeff d (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f))) _ hM
    (squeeze_zero (fun d => by positivity) (fun d => by
      rw [hn]; exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)) (fn_deg_lim hK))
    hB (fun d => by rw [hn]; exact hf d) (onZ io β f) (coeff_onS_eq_finsum io β _)
  exact ⟨G, h1, h2⟩

theorem hasBoundedRep_onZ_one [CompleteSpace CC] (hio : ∀ a, ‖io a‖ = ‖a‖) (S : fn_Set io β r Ξ) (f : padicIntMvPowerSeries p h) :
    hasBoundedRep β r Ξ (onZ io β f) 1 := by
  obtain ⟨K, hK, hM⟩ := exists_hasBoundedRep_monomial_degree S
  exact hasBoundedRep_onZ hio S hK hM f zero_le_one fun d =>
    mul_le_one₀ (PadicInt.norm_le_one _) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem fn_cont : ∀ (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC]
    [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] (io : ℂ_[p] →+* CC) (h : ℕ) (β : (Fin h → ℤ_[p]) → CC),
    (∀ a, ‖io a‖ = ‖a‖) → (∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) →
    ∀ (r : ℝ) (Ξ : Finset (Fin h → ℤ_[p])), 0 < r → (∃ t : CC, ‖t‖ = r) → (∀ a, r * ‖β a‖ ≠ expConvergenceRadius p) →
      (∀ a, ∃! ξ, ξ ∈ Ξ ∧ r * ‖β (a - ξ)‖ < expConvergenceRadius p) → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ f ∈ padicSeriesMaximalIdeal p h ^ k,
      ∃ u, Rep β r (onZ io β f) Ξ u ∧ ∀ a ∈ Ξ, ∀ n, ‖PowerSeries.coeff n (u a)‖ * r ^ n ≤ ε := by
  intro CC _ _ _ _ _ io h β hio hβ r Ξ hr _ hrω hΞ ε hε
  have S : fn_Set io β r Ξ := ⟨fn_padic io hio, hβ, hr, hrω, hΞ⟩
  obtain ⟨K, hK, hM⟩ := exists_hasBoundedRep_monomial_degree S
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (show (1 : ℝ) / 2 < 1 by norm_num)
  refine ⟨m * K + m, fun f hf => hasBoundedRep_onZ hio S hK hM f hε.le fun d => ?_⟩
  by_cases hd : m * K ≤ d.degree
  · refine (mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)).trans (le_trans ?_ hm.le)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Nat.le_div_iff_mul_le hK).mpr hd)
  · refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    have h1 := AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.maxIdeal_pow_le_maxIdealPowBoundIdeal p h _ hf d
    rw [zpow_neg, zpow_natCast, ← inv_pow] at h1
    have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hp.out.two_le)
    refine h1.trans ((pow_le_pow_left₀ (by positivity) h2 _).trans (le_trans ?_ hm.le))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
end
end AbsoluteGrothendieck.W71.Fn
