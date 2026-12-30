import Gln.GaussianModel.AllRanks.ShtukaField.RecedingLattices

noncomputable section
namespace Grand.Far
open Filter Topology 𝔸 Matrix MeasureTheory Function Pointwise

variable {n : ℕ} {X ε : ℝ} {g : GL (Fin n) 𝔸}

theorem exists_compact_tile (n : ℕ) : ∃ B, IsCompact B ∧ tile (Fin n) ⊆ B :=
  ⟨_, isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Zhat, Set.pi_mono fun _ _ => Set.prod_mono_left Set.Ico_subset_Icc_self⟩

theorem tendsto_recedingFilter₂ {I : Type*} {l : Filter I} {f : I → GL (Fin n) 𝔸} (t : Tendsto (fun i => (realGL (f i)).1) l (𝓝 0))
    (k : ∀ᶠ i in l, finiteGL (f i) ∈ integralGL _) : Tendsto f l (recedingFilter n) := hasBasis_recedingFilter.tendsto_right_iff.2 fun U m => by
  obtain ⟨U₁, u₁, U₂, u₂, sub⟩ := mem_nhds_prod_iff.1 ((split (Fin n)).continuous.tendsto' (0, 0) 0 vec_zero m)
  obtain ⟨N, z, h⟩ := (divisible_ne_zero.and (eventually_lattice_subset u₂)).exists
  obtain ⟨B, c, b⟩ := exists_compact_tile n
  let F (q : Matrix (Fin n) (Fin n) ℝ × (Fin n → 𝔸)) : Euc (Fin n) := WithLp.toLp 2 (q.1 *ᵥ (real ((N : ℚ) • q.2)).ofLp)
  have := c.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun A x => F (A, x) ∈ U₁) fun x _ =>
    Continuous.tendsto' (f := F) (by fun_prop) _ _ (by simp [F]) u₁
  filter_upwards [t.eventually this, k] with i a k v
  obtain ⟨t, m, -⟩ := existsUnique_mem_tile (-((N : ℚ)⁻¹ • ((f i)⁻¹.1 *ᵥ v)))
  refine ⟨(N : ℚ) • t, ?_⟩
  have : address (f i) ((N : ℚ) • t) - v = (f i).1 *ᵥ ((N : ℚ) • (rat t + -((N : ℚ)⁻¹ • ((f i)⁻¹.1 *ᵥ v)))) := by
    simp [address_apply, mulVec_add, mulVec_smul, mulVec_neg, z, sub_eq_add_neg]
  generalize rat t + _ = x at m this
  have y : finite ((N : ℚ) • x) ∈ lattice _ N := by
    rw [map_smul]; simpa only [mul_one] using smul_mem_lattice N ((mem_lattice_one (y := finite x)).2 fun j => (m j trivial).2)
  rw [this, ← joinGL_parts (f i), joinGL_mulVec]
  exact @sub (_, _) ⟨a x (b m), h _ ((integralGL_mem_iff k).2 y)⟩

theorem shrink_comm (X : ℝ) (g : GL (Fin n) 𝔸) : shrink n X * g = g * shrink n X := by
  unfold shrink; split; exacts [by simp, Units.ext (scalar_commute _ (fun _ => .all ..) _)]

@[simp] theorem finiteGL_shrink : finiteGL (shrink n X) = 1 := by
  unfold shrink; split; exacts [by simp, by ext i j; by_cases e : i = j <;> simp [finiteGL, e]]

theorem realGL_shrink (h : X ≠ 0) : (realGL (shrink n X)).1 = X⁻¹ • 1 := by ext i j; by_cases e : i = j <;> simp [shrink, h, realGL, e]

theorem shrink_mul {Y : ℝ} (h : X ≠ 0) (k : Y ≠ 0) : shrink n (X * Y) = shrink n X * shrink n Y :=
  eq_of_realGL_eq_of_finiteGL_eq (Units.ext (by simp [realGL_shrink, h, k, smul_smul])) (by simp)

theorem density_shrink (p : 0 < X) : density (shrink n X) = X ^ n := by
  rw [density, ← joinGL_parts (shrink n X), absDet_joinGL _ (by simp), realGL_shrink p.ne']; simp [abs_of_pos p]

theorem tendsto_shrink : Tendsto (shrink n) atTop (recedingFilter n) := by
  refine tendsto_recedingFilter₂ (.congr' ((eventually_ne_atTop 0).mono fun _ h => (realGL_shrink h).symm) ?_) (by simp)
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (1 : Matrix (Fin n) (Fin n) ℝ)

theorem tendsto_shrink_mul (g : GL (Fin n) 𝔸) : Tendsto (fun X => shrink n X * g) atTop (recedingFilter n) :=
  ((tendsto_mul_recedingFilter g).comp tendsto_shrink).congr fun X => (shrink_comm X g).symm

instance : (recedingFilter n).NeBot := tendsto_shrink.neBot

theorem _root_.Filter.Eventually.recedingFilter_rat {P : GL (Fin n) 𝔸 → Prop} (h : ∀ᶠ g in recedingFilter n, P g) : ∀ᶠ g in recedingFilter n, ∀ γ, P (g * ratGL γ) :=
  let ⟨_, m, l⟩ := hasBasis_recedingFilter.eventually_iff.1 h
  (eventually_dense m).mono fun _ d γ => l fun v => let ⟨t, k⟩ := d v; ⟨γ⁻¹.1 *ᵥ t, by simpa [address_mul_rat]⟩

theorem _root_.Filter.Eventually.recedingFilter_compact {P : GL (Fin n) 𝔸 → Prop} (h : ∀ᶠ g in recedingFilter n, P g) {C} (c : IsCompact C) :
    ∀ᶠ g in recedingFilter n, ∀ h ∈ C, P (h * g) := by
  obtain ⟨U, m, l⟩ := hasBasis_recedingFilter.eventually_iff.1 h
  have := c.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun u h => h.1 *ᵥ u ∈ U) fun h _ =>
    Continuous.tendsto' (f := fun q : (Fin n → 𝔸) × GL (Fin n) 𝔸 => q.2.1 *ᵥ q.1) (by fun_prop) _ _ (by simp) m
  exact (eventually_dense this).mono fun g d h k => l fun v => (d (h⁻¹.1 *ᵥ v)).imp fun t a => by simpa [address_mul, mulVec_sub] using a h k

theorem finsum_eq_sum (ψ : ContinuousProfile n) {v S} (l : vectors g (ψ.shift v) ⊆ S) : ∑ᶠ t, ψ (address g t + v) = ∑ t ∈ S, ψ (address g t + v) :=
  finsum_eq_sum_of_support_subset _ fun _ m => l (mem_vectors.2 m)

theorem finsum_mono {ψ χ : ContinuousProfile n} {v v'} (l : ∀ t, ψ (address g t + v) ≤ χ (address g t + v')) : ∑ᶠ t, ψ (address g t + v) ≤ ∑ᶠ t, χ (address g t + v') := by
  rw [finsum_eq_sum ψ Finset.subset_union_left, finsum_eq_sum χ Finset.subset_union_right]; exact Finset.sum_le_sum fun t _ => l t

theorem le_integral_of_finsum {ψ : ContinuousProfile n} {c : ℝ} (h : ∀ v, c ≤ ∑ᶠ t, ψ (address g t + v)) : c / density g ≤ ∫ u, ψ u := by
  obtain ⟨B, k, b⟩ := exists_compact_tile n
  have i (v) : Integrable fun x => ψ (v + g.1 *ᵥ x) := by
    simpa only [inv_inv, add_comm v] using show Integrable (fun x => ψ (g⁻¹⁻¹.1 *ᵥ x + v)) from
      ((ψ.shift v).move g⁻¹).continuous.integrable_of_hasCompactSupport ((ψ.shift v).move g⁻¹).hasCompactSupport
  have f := finite_address g ((IsCompact.prod ψ.hasCompactSupport k).image (f := fun q => q.1 - g.1 *ᵥ q.2) (by fun_prop))
  have z {x} (m : x ∈ tile _) : support (fun t => ψ (address g t + g.1 *ᵥ x)) ⊆ f.toFinset :=
    fun t s => f.mem_toFinset.2 ⟨(_, x), ⟨subset_tsupport ψ s, b m⟩, by simp⟩
  rw [div_le_iff₀' (density_pos g), density, ← smul_eq_mul, ← integral_mulVec,
    (isAddFundamentalDomain measurableSet_tile existsUnique_mem_tile).integral_eq_tsum'' _ (by simpa using i 0),
    ← (AddMonoidHom.ofInjective (f := (rat (ι := Fin n)).toAddMonoidHom) rat_injective).toEquiv.tsum_eq]
  change c ≤ ∑' t, ∫ x in tile _, ψ (g.1 *ᵥ (rat t + x))
  simp only [mulVec_add, ← address_apply]
  rw [tsum_eq_sum (s := f.toFinset) fun t o => setIntegral_eq_zero_of_forall_eq_zero fun x m => not_not.1 fun s => o (z m s),
    ← integral_finsetSum _ fun t _ => (i _).integrableOn]
  simpa [Measure.real] using setIntegral_ge_of_const_le_real measurableSet_tile (by simp)
    (fun x m => (h _).trans_eq (finsum_eq_sum_of_support_subset _ (z m))) (integrable_finsetSum _ fun t _ => (i _).integrableOn)

theorem exists_cutoff {K : Set (Fin n → 𝔸)} (k : IsCompact K) : ∃ χ : ContinuousProfile n, (∀ u ∈ K, χ u = 1) ∧ ∀ u, χ u ∈ Set.Icc 0 1 :=
  let ⟨χ, one, _, c, r⟩ := exists_continuous_one_zero_of_isCompact k isClosed_empty (by simp)
  ⟨⟨χ, c⟩, one, r⟩

theorem exists_dominant {P : Type} [TopologicalSpace P] {f : P → (Fin n → 𝔸) → ℝ} (c : Continuous ↿f) {a₀ K} (k : IsCompact K)
    (s : ∀ᶠ a in 𝓝 a₀, support (f a) ⊆ K) (p : 0 < ε) : ∃ χ : ContinuousProfile n, ∫ u, χ u < ε ∧ ∀ᶠ a in 𝓝 a₀, ∀ u, |f a u - f a₀ u| ≤ χ u := by
  obtain ⟨χ, one, r⟩ := exists_cutoff k
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt p (∫ u, χ u)
  refine ⟨δ • χ, by simpa [integral_const_mul, mul_comm _ δ] using l, ?_⟩
  filter_upwards [s, k.eventually_forall_of_forall_eventually (P := fun a u => |f a u - f a₀ u| < δ) fun u _ =>
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)] with a o h u
  by_cases m : u ∈ K
  · simpa [one u m] using (h u m).le
  · simpa [support_subset_iff'.1 o u m, support_subset_iff'.1 s.self_of_nhds u m, d] using (r u).1

theorem ContinuousProfile.exists_dominant (ψ : ContinuousProfile n) (p : 0 < ε) : ∃ χ : ContinuousProfile n, ∫ u, χ u < ε ∧ ∀ᶠ v in 𝓝 0, ∀ u, |ψ (u + v) - ψ u| ≤ χ u := by
  obtain ⟨K, k, m⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  simpa using Far.exists_dominant (f := fun v u => ψ (u + v)) (by fun_prop) (IsCompact.add ψ.hasCompactSupport k.neg)
    (eventually_of_mem m fun v m u s => ⟨_, subset_tsupport ψ s, -v, by simpa, by simp⟩) p

theorem eventually_even (ψ : ContinuousProfile n) (p : 0 < ε) : ∀ᶠ g in recedingFilter n, ∀ v, |(∑ᶠ t, ψ (address g t + v)) / density g - ∫ u, ψ u| < ε := by
  have (ψ : ContinuousProfile n) : ∀ᶠ g in recedingFilter n, ∀ v, (∑ᶠ t, ψ (address g t + v)) / density g < (∫ u, ψ u) + ε := by
    obtain ⟨χ, l, h⟩ := ψ.exists_dominant p
    filter_upwards [eventually_dense h] with g d v
    refine (le_integral_of_finsum (ψ := ψ + χ) fun v' => ?_).trans_lt ((integral_add ψ.integrable χ.integrable).trans_lt (by linarith))
    obtain ⟨s, k⟩ := d (v' - v)
    rw [← finsum_comp_equiv (.addRight s)]
    simp only [Equiv.coe_addRight, map_add, add_assoc]
    refine finsum_mono fun t => sub_le_iff_le_add'.1 (le_trans (le_of_eq ?_) (le_of_abs_le (k _)))
    congr 2; abel
  filter_upwards [this ψ, this (-ψ)] with g a b v
  have := b v
  simp only [CompactlySupportedContinuousMap.neg_apply, finsum_neg_distrib, integral_neg, neg_div] at this
  exact abs_lt.2 ⟨by linarith, by linarith [a v]⟩

theorem tendsto_finsum (ψ : ContinuousProfile n) : Tendsto (fun g => (∑ᶠ t, ψ (address g t)) / density g) (recedingFilter n) (𝓝 (∫ u, ψ u)) :=
  Metric.tendsto_nhds.2 fun _ p => (eventually_even ψ p).mono fun _ h => by simpa [Real.dist_eq] using h 0

theorem degree_eq_finsum (ψ : ContinuousProfile n) : degree g ψ = (∑ᶠ t, max (ψ (address g t)) 0) / density g :=
  congrArg (· / _) (finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 (by simp +contextual))).symm

theorem eventually_degree (ψ : ContinuousProfile n) (p : 0 < ε) : ∀ᶠ g in recedingFilter n, ∀ v, |degree g (ψ.shift v) - ∫ u, max (ψ u) 0| < ε := by
  simpa [degree_eq_finsum] using eventually_even (ψ ⊔ 0) p

theorem tendsto_degree (ψ : ContinuousProfile n) : Tendsto (degree · ψ) (recedingFilter n) (𝓝 (∫ u, max (ψ u) 0)) := by
  simpa [degree_eq_finsum] using tendsto_finsum (ψ ⊔ 0)

theorem degree_mono {ψ χ : ContinuousProfile n} (l : ∀ u, ψ u ≤ χ u) : degree g ψ ≤ degree g χ := by
  rw [degree_eq (S := vectors g ψ ∪ vectors g χ) (by simp +contextual), degree_eq (S := vectors g ψ ∪ vectors g χ) (by simp +contextual)]
  gcongr; exacts [(density_pos g).le, l _]

theorem exists_card_le {K : Set (Fin n → 𝔸)} (k : IsCompact K) :
    ∃ C > 0, ∀ᶠ g in recedingFilter n, ∀ v (S : Finset (Fin n → ℚ)), (∀ t ∈ S, address g t + v ∈ K) → S.card ≤ C * density g := by
  obtain ⟨χ, one, -⟩ := exists_cutoff k
  refine ⟨1 + ∫ u, max (χ u) 0, by positivity, (eventually_degree χ one_pos).mono fun g h v S m => ?_⟩
  refine le_trans ?_ ((div_le_iff₀ (density_pos g)).1 (sub_le_iff_le_add.1 (le_of_abs_le (h v).le)))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := S) (fun t s => by simp [one _ (m t s)]) fun _ _ _ => le_sup_right)
  simp +contextual [one _ (m _ _)]

theorem tendsto_density [NeZero n] : Tendsto density (recedingFilter n) atTop := tendsto_atTop.2 fun B => by
  obtain ⟨C, p, h⟩ := exists_card_le (isCompact_singleton (x := (0 : Fin n → 𝔸)))
  obtain ⟨X, z, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_pow_atTop (NeZero.ne n)).eventually_ge_atTop (C * B))).exists
  filter_upwards [(tendsto_mul_recedingFilter (shrink n X)⁻¹).eventually h] with g h
  have := mul_le_mul_of_nonneg_left (h 0 {0} (by simp)) (density_pos (shrink n X)).le
  rw [mul_left_comm, ← density_mul, density_shrink z] at this
  exact le_of_mul_le_mul_left (l.trans (by simpa using this)) p

theorem eventually_degree_abs {χ : ContinuousProfile n} (l : ∫ u, χ u < ε) : ∀ᶠ g in recedingFilter n, ∀ (ψ : ContinuousProfile n) v, (∀ u, |ψ u| ≤ χ (u + v)) → degree g |ψ| ≤ ε := by
  filter_upwards [eventually_even χ (sub_pos.2 l)] with g h ψ v b
  refine (degree_mono (χ := χ.shift v) b).trans ?_
  simp only [degree_eq_finsum, ContinuousProfile.shift_apply, max_eq_left ((abs_nonneg _).trans (b _))]
  linarith [lt_of_abs_lt (h v)]

theorem eventually_degree_shift (ψ : ContinuousProfile n) (p : 0 < ε) : ∀ᶠ q in 𝓝 0 ×ˢ recedingFilter n, ∀ v, degree q.2 |ψ.shift (v + q.1) - ψ.shift v| ≤ ε :=
  let ⟨_, l, h⟩ := ψ.exists_dominant p
  (h.prod_mk (eventually_degree_abs l)).mono fun _ h v => h.2 _ v fun u => by simpa [add_assoc] using h.1 (u + v)

instance : WeaklyLocallyCompactSpace (GL (Fin n) 𝔸) :=
  have : WeaklyLocallyCompactSpace (Matrix (Fin n) (Fin n) 𝔸) := inferInstanceAs (WeaklyLocallyCompactSpace (Fin n → Fin n → 𝔸))
  inferInstance

@[fun_prop] theorem continuous_density : Continuous (density (n := n)) := continuous_absDet.inv₀ fun g => (absDet_pos g).ne'

theorem eventually_degree_move (ψ : ContinuousProfile n) (p : 0 < ε) : ∀ᶠ q in 𝓝 1 ×ˢ recedingFilter n, degree q.2 |density q.1 • ψ.move q.1 - ψ| ≤ ε := by
  obtain ⟨K, k, m⟩ := exists_compact_mem_nhds (1 : GL (Fin n) 𝔸)
  obtain ⟨χ, l, h⟩ := exists_dominant (f := fun (h : GL (Fin n) 𝔸) u => density h * ψ (h⁻¹.1 *ᵥ u)) (by fun_prop)
    ((k.prod ψ.hasCompactSupport).image (f := fun q => q.1.1 *ᵥ q.2) (by fun_prop))
    (eventually_of_mem m fun h m u s => ⟨(h, h⁻¹.1 *ᵥ u), ⟨m, subset_tsupport ψ (right_ne_zero_of_mul s)⟩, by simp⟩) p
  exact (h.prod_mk (eventually_degree_abs l)).mono fun _ h => h.2 _ 0 fun u => by simpa using h.1 u

end Grand.Far
