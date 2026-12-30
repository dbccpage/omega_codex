import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.CoverMultiplicities.Counting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxCalculus.SublatticeRange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.ClassClusters


namespace AbsoluteGrothendieck.W80.Mu
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W72.Step

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}

theorem eventually_lt_dist_class_of_not_class_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (z : PtAtEveryPrime M) (y : z.G.CC) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ¬ z.Cl y → ∀ κ, z.Cl κ → μ < ‖κ - y‖ := by
  by_cases hy : z.Cl y
  · exact Eventually.of_forall fun _ h => absurd hy h
  obtain ⟨XX, hX⟩ := (hC X M z).2.2.2.1
  filter_upwards [(eventually_all_finset XX).mpr fun x hx =>
    st_gap_atEveryPrime hC z (x := x) (y := y) fun h => hy (st_cl_atEveryPrime hC z h (hX.1 x hx))] with μ hμ _ κ hκ
  obtain ⟨x, hx, a, rfl⟩ := hX.2.2 κ hκ
  exact hμ x hx a

open Classical in
theorem sum_multiplicity_near_eq_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (s : StepAtEveryPrime z z') {μ C : ℝ} (hN : s.Fine μ C) (y : z.G.CC)
    (hy : ¬ z.Cl y → ∀ κ, z.Cl κ → μ < ‖κ - y‖) {XX : Finset z'.G.CC} (hX : z'.Reps XX) :
    ∑ x ∈ XX.filter (fun x => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ (s.φ y) x), z'.m x = z.m y := by
  by_cases h : z.Cl y
  · rw [← (hN.2.2.2.2.1 XX hX y h).1]
    exact Finset.sum_congr (Finset.filter_congr fun x hx => (cluster_iff_near₃_atEveryPrime s hC hN.2.1
      (Fox.range_comp_iff_exists_cong_atEveryPrime M M' s.k s.π s.hV s.hπ z.β) (hN.2.2.2.1 x (hX.1 x hx)) h).symm) fun _ _ => rfl
  · rw [Nat.eq_zero_of_not_pos h]
    refine Finset.sum_eq_zero fun x hx => ?_
    obtain ⟨h1, a, ha⟩ := Finset.mem_filter.mp hx
    obtain ⟨κ, n1, n2⟩ := hN.2.2.2.1 x (hX.1 x h1)
    refine absurd (hy h _ (st_cl_atEveryPrime hC z ⟨-s.π a, rfl⟩ n1.1)) (not_lt.mpr ?_)
    have e : s.φ (κ + z.β (-s.π a) - y) = (x - s.φ y - s.φ (z.β (s.π a))) + -(x - s.φ κ) := by
      rw [et_neg_atEveryPrime, map_sub, map_add, map_neg]; ring
    rw [← s.φ_norm, e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))

theorem near_add_beta_iff_cong_atEveryPrime (s : StepAtEveryPrime z z') (hπ : Function.Surjective s.π) {μ c : ℝ} {k : ℕ} (hμ : 0 ≤ μ) (hc : 0 < c)
    (hc' : ∀ a, c * ‖a‖ ≤ ‖z.β a‖) (hk : μ ≤ c * (p : ℝ) ^ (-(k : ℤ)))
    (hl : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) {y x : z'.G.CC} {b : M'.B}
    (hb : ‖x - y - s.φ (z.β (s.π b))‖ ≤ μ) (a : M'.B) :
    IsNearModLattice (fun a => s.φ (z.β ((p : ℤ_[p]) ^ k • s.π a))) μ y (x + z'.β a) ↔ Cong k (s.π a) (-s.π b) := by
  have h1 : ∀ t : M'.B, x + z'.β a - y - s.φ (z.β ((p : ℤ_[p]) ^ k • s.π t)) =
      ((x - y - s.φ (z.β (s.π b))) + (z'.β a - s.φ (z.β (s.π a)))) +
        s.φ (z.β (s.π a + s.π b - (p : ℤ_[p]) ^ k • s.π t)) := fun t => by
    rw [et_sub_atEveryPrime, et_add_atEveryPrime, map_sub, map_add]; ring
  have h2 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb (et_diff_atEveryPrime s hμ hl a))
  constructor
  · rintro ⟨t, ht⟩
    have h3 : ‖s.φ (z.β (s.π a + s.π b - (p : ℤ_[p]) ^ k • s.π t))‖ ≤ μ := by
      rw [eq_neg_add_of_add_eq (h1 t).symm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) ht)
    rw [s.φ_norm] at h3
    have h4 := le_of_mul_le_mul_left ((hc' _).trans (h3.trans hk)) hc
    intro i
    have h5 := Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp
      ((norm_le_pi_norm _ i).trans h4))
    simpa using dvd_add h5 (Dvd.intro (s.π t i) rfl)
  · intro h
    obtain ⟨t, ht⟩ := cong_iff_exists_add_prime_pow_smul.mp h
    obtain ⟨t, rfl⟩ := hπ t
    refine ⟨t, ?_⟩
    show ‖x + z'.β a - y - s.φ (z.β ((p : ℤ_[p]) ^ k • s.π t))‖ ≤ μ
    rw [h1, show s.π a + s.π b - (p : ℤ_[p]) ^ k • s.π t = 0 by rw [ht]; abel, et_zero_atEveryPrime, map_zero, add_zero]
    exact h2

open Classical in
theorem sum_multiplicity_near_scaled_eq_mul_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (s : StepAtEveryPrime z z') (hπ : Function.Surjective s.π) {μ c : ℝ} {k n : ℕ} (hμ : 0 ≤ μ)
    (hc : 0 < c) (hc' : ∀ a, c * ‖a‖ ≤ ‖z.β a‖) (hk : μ ≤ c * (p : ℝ) ^ (-(k : ℤ)))
    (hl : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) {XX : Finset z'.G.CC} (hX : z'.Reps XX)
    {Ξ : Finset M'.B} (hΞ : ∀ b : M.B, (Ξ.filter fun ξ => Cong k (s.π ξ) b).card = n) (y : z'.G.CC) :
    ∑ x ∈ ((XX ×ˢ Ξ).image fun u => u.1 + z'.β u.2).filter
      (fun x => IsNearModLattice (fun a => s.φ (z.β ((p : ℤ_[p]) ^ k • s.π a))) μ y x), z'.m x =
      n * ∑ x ∈ XX.filter (fun x => IsNearModLattice (fun a => s.φ (z.β (s.π a))) μ y x), z'.m x := by
  obtain ⟨c1, hc1, hc1'⟩ := (hC X M' z').2.1
  rw [Finset.sum_filter, Finset.sum_image, Finset.sum_product, Finset.sum_filter, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hm : ∀ a, z'.m (x + z'.β a) = z'.m x := fun a => (((hC X M' z').2.2.2.2.2.2.1 x).2.2.2.1 _ ⟨a, rfl⟩).1
    simp only [hm]
    split_ifs with h
    · obtain ⟨b, hb⟩ := h
      simp only [near_add_beta_iff_cong_atEveryPrime s hπ hμ hc hc' hk hl hb]
      rw [← Finset.sum_filter, Finset.sum_const, hΞ, smul_eq_mul]
    · refine Finset.sum_eq_zero fun a _ => if_neg fun ⟨t, ht⟩ => h ?_
      exact st_nr_atEveryPrime s hμ hl ⟨(p : ℤ_[p]) ^ k • t, by simpa only [map_smul] using ht⟩ (et_symm_atEveryPrime z' ⟨a, rfl⟩)
  · rintro ⟨x, a⟩ h1 ⟨x', a'⟩ h2 e
    obtain ⟨h3, -⟩ := Finset.mem_product.mp h1
    obtain ⟨h4, -⟩ := Finset.mem_product.mp h2
    obtain rfl : x = x' := hX.2.1 x h3 x' h4 ⟨a - a', by rw [et_sub_atEveryPrime]; linear_combination -e⟩
    exact congrArg _ (et_inj_atEveryPrime z' hc1 hc1' (add_left_cancel e))

end

end AbsoluteGrothendieck.W80.Mu
