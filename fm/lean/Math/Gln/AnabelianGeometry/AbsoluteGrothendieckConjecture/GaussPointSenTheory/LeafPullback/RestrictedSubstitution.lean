import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Filter Topology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem sub_prod_eq {n : ℕ} (r : ℝ) (t : Fin n →₀ ℕ) :
    t.prod (fun _ e => r ^ e) = r ^ t.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem sub_norm_finsum_le {ι : Type*} (f : ι → K) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i, ‖f i‖ ≤ M) : ‖∑ᶠ i, f i‖ ≤ M := by
  by_cases hs : (Function.support f).Finite
  · rw [finsum_eq_sum f hs]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM (fun i _ => hf i)
  · rw [finsum_of_infinite_support hs, norm_zero]
    exact hM

def integralPowerSeriesSubring (g : ℕ) : Subring (MvPowerSeries (Fin g) K) where
  carrier := {f | ∀ I, ‖coeff I f‖ ≤ 1}
  zero_mem' := by intro I; simp
  one_mem' := by
    intro I
    rw [coeff_one]
    split_ifs <;> simp
  add_mem' := by
    intro a b ha hb I
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha I) (hb I))
  neg_mem' := by
    intro a ha I
    rw [map_neg, norm_neg]
    exact ha I
  mul_mem' := by
    intro a b ha hb I
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (ha _) (norm_nonneg _) (hb _)

def seriesOrderAtLeast {g : ℕ} (n : ℕ) (f : MvPowerSeries (Fin g) K) : Prop :=
  ∀ I : Fin g →₀ ℕ, I.degree < n → coeff I f = 0

theorem seriesOrderAtLeast_mul {g : ℕ} {m n : ℕ} {f f' : MvPowerSeries (Fin g) K}
    (hf : seriesOrderAtLeast m f) (hf' : seriesOrderAtLeast n f') : seriesOrderAtLeast (m + n) (f * f') := by
  intro I hI
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx : x.1 + x.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hd : x.1.degree + x.2.degree = I.degree := by rw [← map_add, hx]
  rcases lt_or_ge x.1.degree m with h1 | h1
  · rw [hf _ h1, zero_mul]
  · have h2 : x.2.degree < n := by omega
    rw [hf' _ h2, mul_zero]

theorem seriesOrderAtLeast_zero {g : ℕ} (f : MvPowerSeries (Fin g) K) : seriesOrderAtLeast 0 f := by
  intro I hI; omega

theorem seriesOrderAtLeast_one {g : ℕ} {f : MvPowerSeries (Fin g) K} (hf : constantCoeff f = 0) :
    seriesOrderAtLeast 1 f := by
  intro I hI
  have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
  rw [this, coeff_zero_eq_constantCoeff_apply, hf]

theorem seriesOrderAtLeast_pow {g : ℕ} {f : MvPowerSeries (Fin g) K} (hf : constantCoeff f = 0) (k : ℕ) :
    seriesOrderAtLeast k (f ^ k) := by
  induction k with
  | zero => exact seriesOrderAtLeast_zero _
  | succ k ih => rw [pow_succ]; exact seriesOrderAtLeast_mul ih (seriesOrderAtLeast_one hf)

section Prod

variable {h g : ℕ} {a : Fin h → MvPowerSeries (Fin g) K}

theorem sub_prod_ord (ha0 : ∀ i, constantCoeff (a i) = 0) (J : Fin h →₀ ℕ) :
    seriesOrderAtLeast J.degree (J.prod fun s e => a s ^ e) := by
  classical
  rw [Finsupp.prod, Finsupp.degree_apply]
  induction J.support using Finset.induction_on with
  | empty => simpa using seriesOrderAtLeast_zero (1 : MvPowerSeries (Fin g) K)
  | insert s T hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact seriesOrderAtLeast_mul (seriesOrderAtLeast_pow (ha0 s) _) ih

theorem sub_prod_int (ha1 : ∀ i I, ‖coeff I (a i)‖ ≤ 1) (J : Fin h →₀ ℕ) :
    ∀ I, ‖coeff I (J.prod fun s e => a s ^ e)‖ ≤ 1 := by
  have : (J.prod fun s e => a s ^ e) ∈ integralPowerSeriesSubring (K := K) g := by
    rw [Finsupp.prod]
    exact Subring.prod_mem _ fun s _ => Subring.pow_mem _ (show a s ∈ integralPowerSeriesSubring (K := K) g from ha1 s) _
  exact this

theorem norm_coeff_subst_mul_pow_degree_le (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i I, ‖coeff I (a i)‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (f : MvPowerSeries (Fin h) K) (I : Fin g →₀ ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hJ : ∀ J : Fin h →₀ ℕ, J.degree ≤ I.degree → ‖coeff J f‖ * r ^ I.degree ≤ M) :
    ‖coeff I (subst a f)‖ * r ^ I.degree ≤ M := by
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst ha]
  have hrI : 0 ≤ r ^ I.degree := pow_nonneg hr0 _
  rcases eq_or_lt_of_le hrI with h0 | hpos
  · rw [← h0, mul_zero]; exact hM
  rw [← le_div_iff₀ hpos]
  refine sub_norm_finsum_le _ (div_nonneg hM hrI) fun J => ?_
  rw [smul_eq_mul, norm_mul, le_div_iff₀ hpos]
  by_cases hd : J.degree ≤ I.degree
  · calc ‖coeff J f‖ * ‖coeff I (J.prod fun s e => a s ^ e)‖ * r ^ I.degree
        ≤ ‖coeff J f‖ * 1 * r ^ I.degree := by
          gcongr
          exact sub_prod_int ha1 J I
      _ = ‖coeff J f‖ * r ^ I.degree := by ring
      _ ≤ M := hJ J hd
  · rw [sub_prod_ord ha0 J I (by omega), norm_zero, mul_zero, zero_mul]
    exact hM

end Prod

theorem tate_restricted_of_radius_le_and_polyradiusGaussNorm_le {h : ℕ} {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') {f : MvPowerSeries (Fin h) K}
    (hf : f ∈ tateAlgebraEqualRadius K h r') :
    f ∈ tateAlgebraEqualRadius K h r ∧ polyradiusGaussNorm (fun _ : Fin h => r) f ≤ polyradiusGaussNorm (fun _ : Fin h => r') f := by
  have hf' : Tendsto (fun t : Fin h →₀ ℕ => ‖coeff t f‖ * r' ^ t.degree) cofinite (𝓝 0) := by
    have := hf
    simp only [tateAlgebraEqualRadius, polyradiusTateAlgebra, IsRestricted.subring] at this
    change Tendsto (fun t : Fin h →₀ ℕ => ‖coeff t f‖ * t.prod (fun _ e => r' ^ e)) cofinite (𝓝 0) at this
    simpa only [sub_prod_eq] using this
  have hle : ∀ t : Fin h →₀ ℕ, ‖coeff t f‖ * r ^ t.degree ≤ ‖coeff t f‖ * r' ^ t.degree := fun t =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrr _) (norm_nonneg _)
  have h0 : ∀ t : Fin h →₀ ℕ, 0 ≤ ‖coeff t f‖ * r ^ t.degree := fun t =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)
  refine ⟨?_, ?_⟩
  · show Tendsto (fun t : Fin h →₀ ℕ => ‖coeff t f‖ * t.prod (fun _ e => r ^ e)) cofinite (𝓝 0)
    simp only [sub_prod_eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf' h0 hle
  · have hbd := hf'.bddAbove_range_of_cofinite
    unfold polyradiusGaussNorm gaussNorm
    simp only [sub_prod_eq]
    refine Real.iSup_le (fun t => (hle t).trans (le_ciSup hbd t)) ?_
    exact (h0 0).trans ((hle 0).trans (le_ciSup hbd 0))

theorem subst_tate {h g : ℕ} {a : Fin h → MvPowerSeries (Fin g) K}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i I, ‖coeff I (a i)‖ ≤ 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {f : MvPowerSeries (Fin h) K} (hf : f ∈ tateAlgebraEqualRadius K h r) :
    subst a f ∈ tateAlgebraEqualRadius K g r ∧
      polyradiusGaussNorm (fun _ : Fin g => r) (subst a f) ≤ polyradiusGaussNorm (fun _ : Fin h => r) f := by
  have hf' : Tendsto (fun t : Fin h →₀ ℕ => ‖coeff t f‖ * r ^ t.degree) cofinite (𝓝 0) := by
    have := hf
    simp only [tateAlgebraEqualRadius, polyradiusTateAlgebra, IsRestricted.subring] at this
    change Tendsto (fun t : Fin h →₀ ℕ => ‖coeff t f‖ * t.prod (fun _ e => r ^ e)) cofinite (𝓝 0) at this
    simpa only [sub_prod_eq] using this
  have hbd := hf'.bddAbove_range_of_cofinite
  set B := polyradiusGaussNorm (fun _ : Fin h => r) f with hB
  have hBt : ∀ J : Fin h →₀ ℕ, ‖coeff J f‖ * r ^ J.degree ≤ B := by
    intro J
    rw [hB]
    unfold polyradiusGaussNorm gaussNorm
    simp only [sub_prod_eq]
    exact le_ciSup hbd J
  have hB0 : 0 ≤ B := (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)).trans (hBt 0)
  have hmain : ∀ I : Fin g →₀ ℕ, ‖coeff I (subst a f)‖ * r ^ I.degree ≤ B := by
    intro I
    refine norm_coeff_subst_mul_pow_degree_le ha0 ha1 hr0.le f I hB0 fun J hJ => ?_
    refine le_trans ?_ (hBt J)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hJ) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · show Tendsto (fun t : Fin g →₀ ℕ => ‖coeff t (subst a f)‖ * t.prod (fun _ e => r ^ e)) cofinite (𝓝 0)
    simp only [sub_prod_eq]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hfin : {J : Fin h →₀ ℕ | ¬ (‖coeff J f‖ * r ^ J.degree < ε / 2)}.Finite :=
      Filter.eventually_cofinite.1 ((Metric.tendsto_nhds.1 hf' (ε / 2) (half_pos hε)).mono
        fun J hJ => by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _)
            (pow_nonneg hr0.le _))] at hJ
          exact hJ)
    obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ J ∈ {J : Fin h →₀ ℕ | ¬ (‖coeff J f‖ * r ^ J.degree < ε / 2)},
        J.degree ≤ D := by
      refine ⟨∑ J ∈ hfin.toFinset, J.degree, fun J hJ => ?_⟩
      exact Finset.single_le_sum (f := fun J => J.degree) (fun _ _ => Nat.zero_le _)
        ((Set.Finite.mem_toFinset hfin).2 hJ)
    obtain ⟨K0, hK0⟩ : ∃ K0 : ℕ, B * r ^ K0 < ε / 2 := by
      have ht : Tendsto (fun k : ℕ => B * r ^ k) atTop (𝓝 (B * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul B
      rw [mul_zero] at ht
      exact (ht.eventually (gt_mem_nhds (half_pos hε))).exists
    have hfinI : {I : Fin g →₀ ℕ | I.degree ≤ D + K0}.Finite := Finsupp.finite_of_degree_le _
    refine Filter.eventually_cofinite.2 (hfinI.subset fun I hI => ?_)
    simp only [Set.mem_setOf_eq] at hI ⊢
    by_contra hlt
    push_neg at hlt
    apply hI
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))]
    refine lt_of_le_of_lt (norm_coeff_subst_mul_pow_degree_le ha0 ha1 hr0.le f I (half_pos hε).le fun J hJ => ?_)
      (half_lt_self hε)
    by_cases hJl : ‖coeff J f‖ * r ^ J.degree < ε / 2
    · refine le_trans ?_ hJl.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le hJ) (norm_nonneg _)
    · have hJD : J.degree ≤ D := hD J hJl
      have hsplit : r ^ I.degree = r ^ J.degree * r ^ (I.degree - J.degree) := by
        rw [← pow_add]; congr 1; omega
      have hK : r ^ (I.degree - J.degree) ≤ r ^ K0 :=
        pow_le_pow_of_le_one hr0.le hr1.le (by omega)
      calc ‖coeff J f‖ * r ^ I.degree
          = (‖coeff J f‖ * r ^ J.degree) * r ^ (I.degree - J.degree) := by rw [hsplit]; ring
        _ ≤ B * r ^ K0 := mul_le_mul (hBt J) hK (pow_nonneg hr0.le _) hB0
        _ ≤ ε / 2 := hK0.le
  · unfold polyradiusGaussNorm gaussNorm
    simp only [sub_prod_eq]
    exact Real.iSup_le hmain hB0

theorem norm_coeff_subst_le_one {h g : ℕ} {a : Fin h → MvPowerSeries (Fin g) K}
    (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i I, ‖coeff I (a i)‖ ≤ 1)
    {f : MvPowerSeries (Fin h) K} (hf : ∀ I, ‖coeff I f‖ ≤ 1) : ∀ I, ‖coeff I (subst a f)‖ ≤ 1 := by
  intro I
  have := norm_coeff_subst_mul_pow_degree_le ha0 ha1 zero_le_one f I zero_le_one fun J _ => by
    rw [one_pow, mul_one]; exact hf J
  simpa using this

theorem map_tate {K' : Type*} [NontriviallyNormedField K'] [IsUltrametricDist K'] (φ : K →+* K')
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {h : ℕ} {r : ℝ} {f : MvPowerSeries (Fin h) K} (hf : f ∈ tateAlgebraEqualRadius K h r) :
    MvPowerSeries.map φ f ∈ tateAlgebraEqualRadius K' h r ∧
      polyradiusGaussNorm (fun _ : Fin h => r) (MvPowerSeries.map φ f) = polyradiusGaussNorm (fun _ : Fin h => r) f := by
  have e : ∀ t : Fin h →₀ ℕ, ‖coeff t (MvPowerSeries.map φ f)‖ = ‖coeff t f‖ := fun t => by
    rw [coeff_map, hφ]
  refine ⟨?_, ?_⟩
  · show Tendsto (fun t : Fin h →₀ ℕ => ‖coeff t (MvPowerSeries.map φ f)‖ *
      t.prod (fun _ e => r ^ e)) cofinite (𝓝 0)
    simp only [e]
    exact hf
  · unfold polyradiusGaussNorm gaussNorm
    simp only [e]

end

end AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃
