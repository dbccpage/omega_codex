import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.MaximumOnAffinoid

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
variable {C : Type} [NormedField C]

lemma div_quot {W : Set C} {r : RatFunc C} (hp : HasNoPoleOn r W) {z : C} (hz : z ∈ W) :
    ∃ q, HasNoPoleOn q W ∧ ∀ t ∈ W, t ≠ z → ev q t = (ev r t - ev r z) / (t - z) := by
  have h : (r.num - Polynomial.C (ev r z) * r.denom).IsRoot z := by
    simp [ratFunc_eval_def, div_mul_cancel₀ _ (hp z hz)]
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 h
  refine ⟨_, fun t ht => (ratFunc_denom_ne_zero_and_eval_div g r.denom (hp t ht)).1, fun t ht hne => ?_⟩
  have h1 := congrArg (Polynomial.eval t) hg
  simp only [eval_sub, eval_mul, eval_C, eval_X] at h1
  have h2 := hp t ht
  have h3 := sub_ne_zero.2 hne
  rw [(ratFunc_denom_ne_zero_and_eval_div g r.denom h2).2, ratFunc_eval_def r t]
  field_simp
  linear_combination -h1

variable [IsUltrametricDist C]

lemma div_bound (hG : gaussNormPropertiesOverField C) {W : Set C} {z η : C} (h0 : η ≠ 0) (hW : closedBall z ‖η‖ ⊆ W) {d : RatFunc C} (hp : HasNoPoleOn d W)
    {ε : ℝ} (hd : ∀ t ∈ W, ‖ev d t‖ ≤ ε) : ∀ t ∈ W, t ≠ z → ‖(ev d t - ev d z) / (t - z)‖ ≤ ε / ‖η‖ := by
  have hz : z ∈ W := hW (mem_closedBall_self (norm_nonneg _))
  have n0 := norm_pos_iff.2 h0
  have out : ∀ t ∈ W, ‖η‖ ≤ ‖t - z‖ → ‖(ev d t - ev d z) / (t - z)‖ ≤ ε / ‖η‖ := fun t ht h => by
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans (hd z hz)) (ultrametric_norm_sub_le_of_le₆ (hd t ht) (hd z hz)) n0 h
  intro t ht hne
  rcases le_total ‖η‖ ‖t - z‖ with h | h
  · exact out t ht h
  obtain ⟨q, q1, q2⟩ := div_quot hp hz
  rw [← q2 t ht hne]
  refine (norm_eval_le_gaussNorm_on_closedBall hG h0 (fun s hs => q1 s (hW hs)) t (mem_closedBall_iff_norm.2 h)).trans ?_
  refine ratGaussNorm_le_of_dense hG dense_univ h0 {z} fun s hs => ?_
  have h1 := hW (mem_closedBall_iff_norm.2 hs.1.1)
  have h2 := hs.1.2 z (Finset.mem_singleton_self _)
  rw [q2 s h1 (sub_ne_zero.1 (norm_pos_iff.1 (n0.trans_le h2)))]
  exact out s h1 h2

lemma div_main [CompleteSpace C] (hG : gaussNormPropertiesOverField C) {S W : Set C} (hS : Dense S) (hO : IsOpen W) {a : C → C} (ha : IsBoundedApproximableOn a (W ∩ S))
    {z η : C} (h0 : η ≠ 0) (hW : closedBall z ‖η‖ ⊆ W) : ∃ c, IsBoundedApproximableOn (fun t => (a t - c) / (t - z)) (W ∩ (S \ {z})) := by
  have hz : z ∈ W := hW (mem_closedBall_self (norm_nonneg _))
  have n0 := norm_pos_iff.2 h0
  obtain ⟨⟨M, hM⟩, ha⟩ := ha
  have hb : ∀ {r ε}, HasNoPoleOn r (W ∩ S) → (∀ t ∈ W ∩ S, ‖a t - ev r t‖ ≤ ε) → HasNoPoleOn r W ∧ ∀ t ∈ W, ‖ev r t‖ ≤ max M ε := fun h1 h2 =>
    hasNoPoleOn_and_norm_le_of_dense hO hS h1 fun t ht => by
      simpa only [sub_sub_cancel] using ultrametric_norm_sub_le_of_le₆ ((hM t ht).trans (le_max_left _ _)) ((h2 t ht).trans (le_max_right _ _))
  have hd : ∀ {r s ε}, HasNoPoleOn r W → HasNoPoleOn s W → (∀ t ∈ W ∩ S, ‖a t - ev r t‖ ≤ ε) → (∀ t ∈ W ∩ S, ‖a t - ev s t‖ ≤ ε) →
      HasNoPoleOn (r - s) W ∧ ∀ t ∈ W, ‖ev (r - s) t‖ ≤ ε := fun h1 h2 h3 h4 =>
    hasNoPoleOn_and_norm_le_of_dense hO hS (fun t ht => (ratFunc_denom_ne_zero_and_eval_sub (h1 t ht.1) (h2 t ht.1)).1) fun t ht => by
      rw [(ratFunc_denom_ne_zero_and_eval_sub (h1 t ht.1) (h2 t ht.1)).2]
      simpa only [sub_sub_sub_cancel_left] using ultrametric_norm_sub_le_of_le₆ (h4 t ht) (h3 t ht)
  choose R R1 R2 using fun k : ℕ => ha (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
  have R3 := fun k => (hb (R1 k) (R2 k)).1
  have T : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : CauchySeq fun k => ev (R k) z := by
    refine cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm => ?_) T
    rw [dist_eq_norm, ← (ratFunc_denom_ne_zero_and_eval_sub (R3 n z hz) (R3 m z hz)).2]
    exact (hd (R3 n) (R3 m) (fun t ht => (R2 n t ht).trans (Nat.one_div_le_one_div hn))
      fun t ht => (R2 m t ht).trans (Nat.one_div_le_one_div hm)).2 z hz
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
  have key : ∀ {r ε}, 0 < ε → HasNoPoleOn r W → (∀ t ∈ W ∩ S, ‖a t - ev r t‖ ≤ ε) → ∀ t ∈ W ∩ (S \ {z}),
      ‖(a t - c) / (t - z) - (ev r t - ev r z) / (t - z)‖ ≤ ε / ‖η‖ := by
    intro r ε hε h1 h2 t ht
    have h3 : Tendsto (fun k => ev (R k) t) atTop (𝓝 (a t)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).le.trans (R2 k t ⟨ht.1, ht.2.1⟩)) T)
    refine le_of_tendsto ((((h3.sub hc).div_const (t - z)).sub_const ((ev r t - ev r z) / (t - z))).norm) ?_
    filter_upwards [T.eventually (ge_mem_nhds hε)] with k hk
    have h4 := hd (R3 k) h1 (fun s hs => (R2 k s hs).trans hk) h2
    have h5 := div_bound hG h0 hW h4.1 h4.2 t ht.1 ht.2.2
    rwa [(ratFunc_denom_ne_zero_and_eval_sub (R3 k t ht.1) (h1 t ht.1)).2, (ratFunc_denom_ne_zero_and_eval_sub (R3 k z hz) (h1 z hz)).2, sub_sub_sub_comm, sub_div] at h5
  refine ⟨c, ?_, fun ε hε => ?_⟩
  · obtain ⟨r, r1, r2⟩ := ha 1 one_pos
    obtain ⟨r3, r4⟩ := hb r1 r2
    refine ⟨1 / ‖η‖ + max M 1 / ‖η‖, fun t ht => ?_⟩
    have h1 := key one_pos r3 r2 t ht
    have h2 := div_bound hG h0 hW r3 r4 t ht.1 ht.2.2
    have h3 := norm_sub_norm_le ((a t - c) / (t - z)) ((ev r t - ev r z) / (t - z))
    linarith
  · obtain ⟨r, r1, r2⟩ := ha (ε * ‖η‖) (mul_pos hε n0)
    obtain ⟨q, q1, q2⟩ := div_quot (hb r1 r2).1 hz
    refine ⟨q, fun t ht => q1 t ht.1, fun t ht => ?_⟩
    have h1 := key (mul_pos hε n0) (hb r1 r2).1 r2 t ht
    rwa [mul_div_cancel_right₀ _ n0.ne', ← q2 t ht.1 ht.2.2] at h1

theorem analyticDifferenceQuotient_of_gaussNormOnDisc : GaussNormOnDisc → AnalyticDifferenceQuotient := by
  intro hG p hp0 C _ _ _ _ _ hp S W a hS hW ha z hz
  have hO := (isClosedDiscsLessOpenDiscs_isClopen hW).isOpen
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hO z hz
  have h1 : ‖(p : C)‖ < 1 := by
    rw [hp]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp0.out.one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hρ h1
  refine div_main (gaussNormPropertiesOverField_of_gaussNormOnDisc hG p C hp) hS hO ha (η := (p : C) ^ n) (pow_ne_zero _ (Nat.cast_ne_zero.2 hp0.out.ne_zero)) ?_
  rw [norm_pow]
  exact (closedBall_subset_ball hn).trans hb

theorem div_holds : GaussNormOnDisc → DiscDomainNormalFormMaximumPrinciple → AnalyticDifferenceQuotient := fun h _ => analyticDifferenceQuotient_of_gaussNormOnDisc h

end ProPGrothendieck.SurfaceActionLimitTower.A
