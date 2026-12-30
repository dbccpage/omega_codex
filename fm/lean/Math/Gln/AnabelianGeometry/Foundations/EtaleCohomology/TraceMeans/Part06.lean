import Gln.AnabelianGeometry.Foundations.Statements.FiniteLevel.PositiveDegreeSpan
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.TraceMeansPart06
open Function PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements PadicSections.G.FunctionFieldLanglands
theorem main : Pts → Lin → HomSystemPurityStatement → SingleModulusStatement → PurityGeneralLinear.F4 := by
  intro hp hL hH hT ka kb _ _ _ l _ A _ _ _ a d N R c γ io C ρ hb h hd hR hρ
  generalize (Finset.univ : Finset (Fin N)) = J
  obtain ⟨K, hK⟩ := (hp ka kb l A hb h.2.1).2.1 d hd
  have sub : ∀ n, RationalPointsOfBasicOpen ka kb a n ⊆ RationalPointsOfBasicOpen ka kb (1 : A) n := fun n z hz => ⟨by simp, hz.2⟩
  have bd : ∀ i n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ‖io ((R i).tr n z)‖ ≤ (R i).d := fun i n hn z hz => by
    obtain ⟨P, hP⟩ := (hL l A).1 (R i) (R i)
    exact ((hH ka kb l A a d io hb h hd P _ _ hP (hR i) (hR i)).2.2 n hn z hz).1
  have := hb.1
  have hq : (0 : ℝ) < Nat.card ka := by exact_mod_cast Nat.card_pos
  induction J using Finset.strongInduction with
  | H J ih =>
  intro hC
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨m, hm, mx⟩ := J.exists_max_image (fun i => ‖io (γ i)‖) hne
  by_cases hr : ‖io (γ m)‖ ≤ ρ
  · intro n _ z _
    rw [Finset.filter_eq_empty_iff.2 fun i hi => not_lt.2 ((mx i hi).trans hr), Finset.sum_empty]
  obtain ⟨r, er⟩ : ∃ r, r = ‖io (γ m)‖ := ⟨_, rfl⟩
  simp only [← er] at mx hr
  rw [not_le] at hr
  have r0 : 0 < r := hρ.trans_lt hr
  let e : ℕ → ℝ := fun n => ∑ i ∈ J with ¬ ‖io (γ i)‖ = r, ‖io (c i)‖ * (R i).d * (‖io (γ i)‖ / r) ^ n
  have e0 : Tendsto e atTop (𝓝 0) := by
    have := tendsto_finsetSum (J.filter fun i => ¬ ‖io (γ i)‖ = r) fun i hi => (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ‖io (γ i)‖ / r) (by positivity)
      ((div_lt_one r0).2 (lt_of_le_of_ne (mx i (Finset.mem_filter.1 hi).1) (Finset.mem_filter.1 hi).2))).const_mul (‖io (c i)‖ * (R i).d)
    simpa using this
  have top := hT ka kb l A a d io hb h hd _ (J.filter fun i => ‖io (γ i)‖ = r) R c γ r r0 (fun i hi => ⟨hR i, (Finset.mem_filter.1 hi).2⟩) (by
    have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := ρ ^ 2 / r ^ 2) (by positivity) ((div_lt_one (by positivity)).2 (by gcongr))).const_mul (2 * C)).add ((e0.pow 2).const_mul (2 * (K : ℝ)))
    simp only [mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at t
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (finsum_nonneg fun z => finsum_nonneg fun _ => by positivity) (by positivity)) ?_ t
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hf := (hK n hn).1.subset (sub n)
    have c1 := hC n hn
    have c2 : (hf.toFinset.card : ℝ) ≤ K * ((Nat.card ka : ℝ) ^ n) ^ d := by
      rw [← Set.ncard_eq_toFinset_card _ hf]
      exact_mod_cast (Set.ncard_le_ncard (sub n) (hK n hn).1).trans (hK n hn).2
    rw [finsum_mem_eq_finite_toFinset_sum _ hf] at c1 ⊢
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ ∑ z ∈ hf.toFinset, (2 * ‖io (∑ i ∈ J, c i * γ i ^ n * (R i).tr n z)‖ ^ 2 + 2 * (e n * r ^ n) ^ 2) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have b : ‖io (∑ i ∈ J with ¬ ‖io (γ i)‖ = r, c i * γ i ^ n * (R i).tr n z)‖ ≤ e n * r ^ n := by
            rw [map_sum, Finset.sum_mul]
            refine norm_sum_le_of_le _ fun i _ => ?_
            have := bd i n hn z (hf.mem_toFinset.1 hz)
            rw [map_mul, map_mul, map_pow, norm_mul, norm_mul, norm_pow, div_pow, mul_assoc (_ * _), div_mul_cancel₀ _ (by positivity), mul_right_comm]
            gcongr
          rw [eq_sub_of_add_eq (Finset.sum_filter_add_sum_filter_not J (fun i => ‖io (γ i)‖ = r) fun i => c i * γ i ^ n * (R i).tr n z), map_sub]
          refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add_right b _)) 2).trans ?_
          nlinarith [sq_nonneg (‖io (∑ i ∈ J, c i * γ i ^ n * (R i).tr n z)‖ - e n * r ^ n)]
      _ ≤ 2 * (C * (ρ ^ 2 * (Nat.card ka : ℝ) ^ d) ^ n) + K * ((Nat.card ka : ℝ) ^ n) ^ d * (2 * (e n * r ^ n) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          gcongr
      _ = _ := by
          rw [div_pow]; field_simp; ring)
  intro n hn z hz
  have k := ih (J.filter fun i => ¬ ‖io (γ i)‖ = r) (Finset.filter_ssubset.2 ⟨m, hm, not_not.2 er.symm⟩) (fun n hn => (finsum_mem_congr rfl fun z hz => by
    rw [← Finset.sum_filter_add_sum_filter_not J (fun i => ‖io (γ i)‖ = r), top n hn z hz, zero_add]).trans_le (hC n hn)) n hn z hz
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => ‖io (γ i)‖ = r), Finset.filter_comm _ (fun i => ¬ ‖io (γ i)‖ = r), k, add_zero, ← top n hn z hz, Finset.filter_filter]
  exact Finset.sum_congr (Finset.filter_congr fun i _ => ⟨fun x => x.2, fun x => ⟨x ▸ hr, x⟩⟩) fun _ _ => rfl
end PadicSections.G.TraceMeansPart06
