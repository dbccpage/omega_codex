import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform.AmiceRing

set_option autoImplicit false

noncomputable section

open PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology

namespace MainClauses.AnabelianReciprocity.ProP.Two.Laplace

variable {P K : Type} [NormedField K] {ω θ θ' : P → K} {ε B B' : ℝ} {f g : K⟦X⟧} {ι : Type*}

theorem exists_tendsto_of_forall_near [CompleteSpace K] {l : Filter ι} [l.NeBot] {u : ι → K}
    (h : ∀ δ > 0, ∃ (v : ι → K) (x : K), Tendsto v l (𝓝 x) ∧ ∀ᶠ k in l, ‖v k - u k‖ ≤ δ) :
    ∃ x, Tendsto u l (𝓝 x) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun δ hδ => ?_⟩)
  obtain ⟨v, x, hv, hu⟩ := h (δ / 4) (by positivity)
  refine ⟨{y | dist y x < δ / 2}, ?_, fun y (hy : dist y x < δ / 2) z (hz : dist z x < δ / 2) => by
    linarith [dist_triangle_right y z x]⟩
  change ∀ᶠ k in l, dist (u k) x < δ / 2
  filter_upwards [hu, Metric.tendsto_nhds.1 hv (δ / 4) (by positivity)] with k h h'
  rw [← dist_eq_norm] at h
  linarith [dist_triangle_left (u k) x (v k)]

variable [IsUltrametricDist K]

theorem exists_net [TopologicalSpace P] [CompactSpace P] (hc : Continuous ω) (hε : 0 < ε) :
    ∃ T : Finset P, (∀ y, ∃ t ∈ T, ‖ω y - ω t‖ ≤ ε) ∧
      ∀ t ∈ T, ∀ u ∈ T, ‖ω t - ω u‖ ≤ ε → t = u := by
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun t => {y | ‖ω y - ω t‖ < ε})
    (fun t => isOpen_lt (by fun_prop) continuous_const)
    fun y _ => Set.mem_iUnion.2 ⟨y, by simpa⟩
  obtain ⟨T, -, hcov, hsep⟩ := exists_centres hε ω S
  refine ⟨T, fun y => ?_, hsep⟩
  obtain ⟨s, hs, hy⟩ := Set.mem_iUnion₂.1 (hS (Set.mem_univ y))
  obtain ⟨t, ht, hst⟩ := hcov s hs
  exact ⟨t, ht, norm_sub_le_trans (le_of_lt hy) hst⟩

theorem isSmooth_indicator (ω : P → K) (ε : ℝ) (a : K) :
    IsSmooth ω ε fun y => if ‖ω y - a‖ ≤ ε then 1 else 0 := fun _ _ h =>
  if_congr ⟨norm_sub_le_trans (by rwa [norm_sub_rev]), norm_sub_le_trans h⟩ rfl rfl

variable [CharZero K]

theorem HasIntegral.unique {x x' : K} (h : HasIntegral ω θ f x) (h' : HasIntegral ω θ f x') :
    x = x' := by
  classical
  obtain ⟨ε, hε, B, F, hθ, hF, rfl⟩ := h
  obtain ⟨ε', hε', B', G, hθ', hG, rfl⟩ := h'
  have hl : F.support ⊆ F.support ∪ G.support := Finset.subset_union_left
  have hr : G.support ⊆ F.support ∪ G.support := Finset.subset_union_right
  have h := hF.sum_eq.trans hG.sum_eq.symm
  rw [F.sum_of_support_subset hl _ (by simp), G.sum_of_support_subset hr _ (by simp)] at h ⊢
  simpa using congrArg constantCoeff (sum_smul_eq_of_sum_eq (θ := θ) (lt_max_of_lt_left hε)
    (fun x _ y _ h => (le_max_iff.1 h).elim (hθ x y) (hθ' x y))
    (fun y _ => (hF.momentBound y).mono hε.le (le_max_left ε ε') (le_max_left B B'))
    (fun y _ => (hG.momentBound y).mono hε'.le (le_max_right ε ε') (le_max_right B B')) h)

theorem HasIntegral.integral_eq {x : K} (h : HasIntegral ω θ f x) : integral ω θ f = x := by
  have hx : ∃ x, HasIntegral ω θ f x := ⟨x, h⟩
  rw [integral, dite_eq_left hx]
  exact hx.choose_spec.unique h

theorem IsExpansion.integral_eq {F : P →₀ K⟦X⟧} (h : IsExpansion ω ε B f F) (hε : 0 < ε)
    (hθ : IsSmooth ω ε θ) : integral ω θ f = F.sum fun y g => θ y * constantCoeff g :=
  HasIntegral.integral_eq ⟨ε, hε, B, F, hθ, h, rfl⟩

theorem HasBound.hasIntegral (h : HasBound ω ε B f) (hε : 0 < ε) (hθ : IsSmooth ω ε θ) :
    HasIntegral ω θ f (integral ω θ f) :=
  ⟨ε, hε, B, _, hθ, h.choose_spec, (h.choose_spec.integral_eq hε hθ).symm⟩

theorem MomentBound.integral_expSeries_mul (h : MomentBound ε B g) (hε : 0 < ε)
    (hθ : IsSmooth ω ε θ) (y : P) :
    integral ω θ (expSeries (ω y) * g) = θ y * constantCoeff g := by
  simp [(h.isExpansion ω y).integral_eq hε hθ]

theorem integral_expSeries (hε : 0 < ε) (hθ : IsSmooth ω ε θ) (y : P) :
    integral ω θ (expSeries (ω y)) = θ y := by
  simpa using (momentBound_C hε.le (1 : K)).integral_expSeries_mul hε hθ y

theorem HasBound.integral_add (hf : HasBound ω ε B f) (hg : HasBound ω ε B' g) (hε : 0 < ε)
    (hθ : IsSmooth ω ε θ) : integral ω θ (f + g) = integral ω θ f + integral ω θ g := by
  obtain ⟨F, hF⟩ := hf.mono hε.le le_rfl (le_max_left B B')
  obtain ⟨G, hG⟩ := hg.mono hε.le le_rfl (le_max_right B B')
  rw [(hF.add hG).integral_eq hε hθ, hF.integral_eq hε hθ, hG.integral_eq hε hθ,
    Finsupp.sum_add_index' (by simp) (by simp [mul_add])]

theorem HasBound.integral_smul (hf : HasBound ω ε B f) (hε : 0 < ε) (hθ : IsSmooth ω ε θ) (c : K) :
    integral ω θ (c • f) = c * integral ω θ f := by
  obtain ⟨F, hF⟩ := hf
  rw [(hF.smul c).integral_eq hε hθ, hF.integral_eq hε hθ, Finsupp.sum_smul_index' (by simp)]
  simp [Finsupp.mul_sum, mul_left_comm]

theorem HasBound.integral_neg (hf : HasBound ω ε B f) (hε : 0 < ε) (hθ : IsSmooth ω ε θ) :
    integral ω θ (-f) = -integral ω θ f := by simpa using hf.integral_smul hε hθ (-1)

theorem HasBound.integral_sub (hf : HasBound ω ε B f) (hg : HasBound ω ε B' g) (hε : 0 < ε)
    (hθ : IsSmooth ω ε θ) : integral ω θ (f - g) = integral ω θ f - integral ω θ g := by
  rw [sub_eq_add_neg, hf.integral_add hg.neg hε hθ, hg.integral_neg hε hθ, sub_eq_add_neg]

@[simp]
theorem integral_zero : integral ω θ 0 = 0 := by
  by_cases h : ∃ x, HasIntegral ω θ 0 x
  · obtain ⟨-, ε, hε, B, F, hθ, hF, -⟩ := h
    simpa using HasBound.integral_smul ⟨F, hF⟩ hε hθ 0
  · rw [integral, dite_eq_right h]

theorem integral_sum (hε : 0 < ε) (hθ : IsSmooth ω ε θ) {S : Finset ι} {f : ι → K⟦X⟧}
    (h : ∀ i ∈ S, HasBound ω ε B (f i)) :
    integral ω θ (∑ i ∈ S, f i) = ∑ i ∈ S, integral ω θ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih h.2]
    exact h.1.integral_add (hasBound_sum hε.le (le_max_right B 0) fun i hi =>
      (h.2 i hi).mono hε.le le_rfl (le_max_left B 0)) hε hθ

theorem integral_sum_expSeries_mul (hε : 0 < ε) (hθ : IsSmooth ω ε θ) {S : Finset ι} (y : ι → P)
    {g : ι → K⟦X⟧} (h : ∀ i ∈ S, MomentBound ε B (g i)) :
    integral ω θ (∑ i ∈ S, expSeries (ω (y i)) * g i) = ∑ i ∈ S, θ (y i) * constantCoeff (g i) := by
  rw [integral_sum hε hθ fun i hi => (h i hi).hasBound_expSeries_mul ω (y i)]
  exact Finset.sum_congr rfl fun i hi => (h i hi).integral_expSeries_mul hε hθ _

theorem HasBound.integral_sum_left (hf : HasBound ω ε B f) (hε : 0 < ε) (S : Finset ι) (c : ι → K)
    {θ : ι → P → K} (hθ : ∀ i ∈ S, IsSmooth ω ε (θ i)) :
    integral ω (fun y => ∑ i ∈ S, c i * θ i y) f = ∑ i ∈ S, c i * integral ω (θ i) f := by
  obtain ⟨F, hF⟩ := hf
  rw [hF.integral_eq hε fun x y h => Finset.sum_congr rfl fun i hi => by rw [hθ i hi x y h]]
  simp only [Finsupp.sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => by rw [hF.integral_eq hε (hθ i hi), ← Finset.mul_sum]; rfl

theorem HasBound.integral_one_left (hf : HasBound ω ε B f) (hε : 0 < ε) :
    integral ω (fun _ => 1) f = constantCoeff f := by
  obtain ⟨F, hF⟩ := hf
  rw [hF.integral_eq hε (isSmooth_const ω ε 1), ← hF.sum_eq]
  simp [Finsupp.sum]

theorem IsAnalytic.integral_one_left (hf : IsAnalytic ω f) :
    integral ω (fun _ => 1) f = constantCoeff f :=
  (hf 1 one_pos).choose_spec.integral_one_left one_pos

theorem IsAnalytic.integral_add (hf : IsAnalytic ω f) (hg : IsAnalytic ω g) (hε : 0 < ε)
    (hθ : IsSmooth ω ε θ) : integral ω θ (f + g) = integral ω θ f + integral ω θ g :=
  (hf ε hε).choose_spec.integral_add (hg ε hε).choose_spec hε hθ

variable [Group P]

theorem HasBound.norm_integral_le (hf : HasBound ω ε B f) (hε : 0 < ε) (hθ : IsSmooth ω ε θ) {M : ℝ}
    (hM : ∀ y, ‖θ y‖ ≤ M) : ‖integral ω θ f‖ ≤ B * M := by
  refine hf.induction (fun y g hg => ?_) fun f g hf hg h h' => ?_
  · rw [hg.integral_expSeries_mul hε hθ, mul_comm]
    exact norm_mul_le_of_le hg.norm_constantCoeff_le (hM y)
  · rw [hf.integral_add hg hε hθ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')

section Characters

variable (hω : ∀ x y, ω (x * y) = ω x + ω y)
include hω

theorem MomentBound.integral_eq (h : MomentBound ε B f) (hε : 0 < ε) (hθ : IsSmooth ω ε θ) :
    integral ω θ f = θ 1 * constantCoeff f := by
  simpa [apply_one_eq_zero hω] using h.integral_expSeries_mul hε hθ 1

theorem integral_C (hε : 0 < ε) (hθ : IsSmooth ω ε θ) (c : K) : integral ω θ (C c) = θ 1 * c := by
  simpa using (momentBound_C hε.le c).integral_eq hω hε hθ

theorem integral_X (hε : 0 < ε) (hθ : IsSmooth ω ε θ) : integral ω θ X = 0 := by
  simpa using (momentBound_X hε).integral_eq hω hε hθ

theorem HasBound.integral_mul (hf : HasBound ω ε B f) (hg : HasBound ω ε B' g) (hε : 0 < ε)
    (hθ : IsSmooth ω ε θ) (hm : ∀ x y, θ (x * y) = θ x * θ y) :
    integral ω θ (f * g) = integral ω θ f * integral ω θ g := by
  refine hf.induction (fun x u hu => ?_) fun a b ha hb h h' => by
    rw [add_mul, (ha.mul hω hg).integral_add (hb.mul hω hg) hε hθ, ha.integral_add hb hε hθ, h, h',
      add_mul]
  have hx := hu.hasBound_expSeries_mul ω x
  refine hg.induction (fun y v hv => ?_) fun a b ha hb h h' => by
    rw [mul_add, (hx.mul hω ha).integral_add (hx.mul hω hb) hε hθ, ha.integral_add hb hε hθ, h, h',
      mul_add]
  rw [mul_mul_mul_comm, ← expSeries_add_eq_mul, ← hω, (hu.mul hv).integral_expSeries_mul hε hθ,
    hu.integral_expSeries_mul hε hθ, hv.integral_expSeries_mul hε hθ, hm, map_mul, mul_mul_mul_comm]

theorem IsAnalytic.integral_mul (hf : IsAnalytic ω f) (hg : IsAnalytic ω g) (hε : 0 < ε)
    (hθ : IsSmooth ω ε θ) (hm : ∀ x y, θ (x * y) = θ x * θ y) :
    integral ω θ (f * g) = integral ω θ f * integral ω θ g :=
  (hf ε hε).choose_spec.integral_mul hω (hg ε hε).choose_spec hε hθ hm

def integralHom (θ : P →* K) (hθ : ∃ ε > 0, IsSmooth ω ε θ) : amiceRing hω →ₐ[K] K where
  toFun f := integral ω θ f
  map_one' := by simpa using integral_C hω hθ.choose_spec.1 hθ.choose_spec.2 1
  map_mul' f g := IsAnalytic.integral_mul hω f.2 g.2 hθ.choose_spec.1 hθ.choose_spec.2 θ.map_mul
  map_zero' := integral_zero
  map_add' f g := IsAnalytic.integral_add f.2 g.2 hθ.choose_spec.1 hθ.choose_spec.2
  commutes' c := by simpa using integral_C hω hθ.choose_spec.1 hθ.choose_spec.2 c

@[simp]
theorem integralHom_apply (θ : P →* K) (hθ : ∃ ε > 0, IsSmooth ω ε θ) (f : amiceRing hω) :
    integralHom hω θ hθ f = integral ω θ f := rfl

end Characters

theorem HasBound.exists_sum_eq (hf : HasBound ω ε B f) {T : Finset P}
    (hT : ∀ y, ∃ t ∈ T, ‖ω y - ω t‖ ≤ ε) :
    ∃ g : P → K⟦X⟧, (∀ t, MomentBound ε B (g t)) ∧ ∑ t ∈ T, expSeries (ω t) * g t = f := by
  classical
  refine hf.induction (fun y g hg => ?_) ?_
  · obtain ⟨t, ht, h⟩ := hT y
    refine ⟨fun u => if u = t then expSeries (ω y - ω t) * g else 0, fun u => ?_, ?_⟩
    · beta_reduce
      split_ifs
      exacts [by simpa using (momentBound_expSeries h).mul hg, hg.zero]
    · simp [ht, ← mul_assoc, ← expSeries_add_eq_mul]
  · rintro _ _ - - ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    exact ⟨g + g', fun t => (hg t).add (hg' t), by simp [mul_add, Finset.sum_add_distrib]⟩

variable [TopologicalSpace P] [CompactSpace P]

section Limits

variable [CompleteSpace K] (hc : Continuous ω) {l : Filter ι} {u : ι → K⟦X⟧}
include hc

theorem hasBound_and_tendsto_integral [l.NeBot] (hε : 0 < ε) (hu : Tendsto u l (𝓝 f))
    (h : ∀ᶠ k in l, HasBound ω ε B (u k)) : HasBound ω ε B f ∧
      ∀ θ, IsSmooth ω ε θ → Tendsto (fun k => integral ω θ (u k)) l (𝓝 (integral ω θ f)) := by
  classical
  obtain ⟨T, hcov, hsep⟩ := exists_net hc hε
  obtain ⟨g, hg⟩ := (h.mono fun k hk => hk.exists_sum_eq hcov).choice
  have key : ∀ t ∈ T, ∃ G, Tendsto (g · t) l (𝓝 G) := fun t ht => by
    have hm (n : ℕ) : ∃ x, Tendsto (fun k => moment n (expSeries (ω t) * g k t)) l (𝓝 x) := by
      refine exists_tendsto_of_forall_near fun δ hδ => ?_
      obtain ⟨Q, hQ⟩ := exists_functional_near (θ := fun y => if y = t then 1 else 0) hε ω T
        (fun x hx y hy h => by rw [hsep x hx y hy h]) B n hδ
      exact ⟨_, _, ((continuous_functional Q).tendsto f).comp hu, hg.mono fun k hk => by
        simpa [hk.2, ht] using hQ (g k) fun t _ => hk.1 t⟩
    choose m hm using hm
    obtain ⟨G, hG⟩ := exists_moment_eq m
    have hlim := (tendsto_iff_moment (f := G).2 fun n => hG n ▸ hm n).const_mul (expSeries (-ω t))
    exact ⟨_, hlim.congr fun k => by simp [← mul_assoc, ← expSeries_add_eq_mul]⟩
  choose! G hG using key
  have hB (t) (ht : t ∈ T) : MomentBound ε B (G t) :=
    (isClosed_momentBound ε B).mem_of_tendsto (hG t ht) (hg.mono fun k hk => hk.1 t)
  obtain rfl : ∑ t ∈ T, expSeries (ω t) * G t = f := tendsto_nhds_unique
    ((tendsto_finsetSum T fun t ht => (hG t ht).const_mul _).congr' (hg.mono fun k hk => hk.2)) hu
  refine ⟨hasBound_sum hε.le h.exists.choose_spec.nonneg fun t ht =>
    (hB t ht).hasBound_expSeries_mul ω t, fun θ hθ => ?_⟩
  rw [integral_sum_expSeries_mul hε hθ (fun t => t) hB]
  refine (tendsto_finsetSum T fun t ht => (((WithPiTopology.continuous_constantCoeff K).tendsto
    _).comp (hG t ht)).const_mul (θ t)).congr' (hg.mono fun k hk => ?_)
  exact (integral_sum_expSeries_mul hε hθ (fun t => t) fun t _ => hk.1 t).symm.trans
    (congrArg _ hk.2)

theorem hasBound_of_tendsto [l.NeBot] (hε : 0 < ε) (hu : Tendsto u l (𝓝 f))
    (h : ∀ᶠ k in l, HasBound ω ε B (u k)) : HasBound ω ε B f :=
  (hasBound_and_tendsto_integral hc hε hu h).1

theorem isAnalytic_of_tendsto [l.NeBot] (hu : Tendsto u l (𝓝 f))
    (h : ∀ ε > 0, ∃ B, ∀ᶠ k in l, HasBound ω ε B (u k)) : IsAnalytic ω f :=
  fun ε hε => (h ε hε).imp fun _ => hasBound_of_tendsto hc hε hu

theorem tendsto_integral (hε : 0 < ε) (hθ : IsSmooth ω ε θ) (hu : Tendsto u l (𝓝 f))
    (h : ∀ᶠ k in l, HasBound ω ε B (u k)) :
    Tendsto (fun k => integral ω θ (u k)) l (𝓝 (integral ω θ f)) := by
  rcases l.eq_or_neBot with rfl | _
  exacts [tendsto_bot, (hasBound_and_tendsto_integral hc hε hu h).2 θ hθ]

theorem isClosed_hasBound (hε : 0 < ε) (B : ℝ) : IsClosed {f | HasBound ω ε B f} :=
  isClosed_iff_forall_filter.2 fun _ _ _ h hf =>
    hasBound_of_tendsto (u := id) hc hε (tendsto_id'.2 hf) (le_principal_iff.1 h)

theorem continuousOn_integral (hε : 0 < ε) (hθ : IsSmooth ω ε θ) (B : ℝ) :
    ContinuousOn (integral ω θ) {f | HasBound ω ε B f} := fun _ _ =>
  tendsto_integral (u := id) (B := B) hc hε hθ (tendsto_id'.2 nhdsWithin_le_nhds)
    self_mem_nhdsWithin

end Limits

theorem mem_range_of_isAnalytic (hω : ∀ x y, ω (x * y) = ω x + ω y) (hc : Continuous ω) {b : K}
    (h0 : f ≠ 0) (hf : IsAnalytic ω f) (hb : IsAnalytic ω (expSeries b * f)) : b ∈ Set.range ω := by
  by_contra hn
  obtain ⟨ε, hε, hfar⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isCompact_range hc).isClosed.compl_mem_nhds hn)
  have hfar (x y : P) : ¬‖ω x - (b + ω y)‖ ≤ ε := fun h => hfar (a := ω (x / y))
    (by rwa [mem_closedBall_iff_norm, apply_div hω, sub_sub, add_comm]) ⟨_, rfl⟩
  obtain ⟨B, F, hF⟩ := hf ε hε
  obtain ⟨B', G, hG⟩ := hb ε hε
  have hF := hF.mono hε.le le_rfl (le_max_left B B')
  have hG := hG.mono hε.le le_rfl (le_max_right B B')
  have eF : ∑ y ∈ F.support, expSeries (ω y) * F y = f := hF.sum_eq
  have eG : ∑ y ∈ G.support, expSeries (ω y) * G y = _ := hG.sum_eq
  have h := sum_smul_eq_of_sum_eq (a := Sum.elim ω fun y => b + ω y) (θ := Sum.elim 1 0)
    (S := G.support.disjSum F.support) (g := Sum.elim G 0) (g' := Sum.elim 0 F) (B := max B B') hε
    (by
      rintro (x | x) - (y | y) - h
      exacts [rfl, (hfar x y h).elim, (hfar y x (by rwa [norm_sub_rev])).elim, rfl])
    (by rintro (y | y) -; exacts [hG.momentBound y, (hG.momentBound y).zero])
    (by rintro (y | y) -; exacts [(hF.momentBound y).zero, hF.momentBound y])
    (by simp [eG, expSeries_add_eq_mul, mul_assoc, ← Finset.mul_sum, eF])
  simp [eG, h0, expSeries_ne_zero_series] at h

omit [TopologicalSpace P] [CompactSpace P] in
theorem HasBound.norm_moment_sub_integral_le (hf : HasBound ω ε B f) (hε : 0 < ε)
    (hθ : IsSmooth ω ε θ) {a : K} {n : ℕ} {R δ : ℝ} (hR : ∀ y, ‖a + ω y‖ ≤ R) (hεR : ε ≤ R)
    (hδ : ε / R * R ^ n ≤ δ) (h : ∀ y, ‖(a + ω y) ^ n - θ y‖ ≤ δ) :
    ‖moment n (expSeries a * f) - integral ω θ f‖ ≤ B * δ := by
  have h0 := hε.trans_le hεR
  have hB := hf.nonneg
  refine hf.induction (fun y g hg => ?_) fun f g hf hg h h' => ?_
  · rw [hg.integral_expSeries_mul hε hθ, ← mul_assoc, ← expSeries_add_eq_mul]
    have htail : MomentBound R (B * (ε / R)) (g - C (constantCoeff g)) := by
      rintro (_ | m)
      · simpa using mul_nonneg hB (div_pos hε h0).le
      · calc _ ≤ B * (ε * ε ^ m) := by simpa [moment, pow_succ'] using hg (m + 1)
          _ ≤ B * (ε * R ^ m) := by gcongr
          _ = _ := by rw [pow_succ]; field_simp
    have hm := (momentBound_expSeries (hR y)).mul htail n
    rw [mul_sub, moment_sub, mul_comm _ (C _), moment_C_mul, moment_expSeries, one_mul,
      mul_assoc] at hm
    refine norm_sub_le_trans (hm.trans (mul_le_mul_of_nonneg_left hδ hB)) ?_
    rw [mul_comm (θ y), ← mul_sub]
    exact norm_mul_le_of_le hg.norm_constantCoeff_le (h y)
  · rw [hf.integral_add hg hε hθ, mul_add, moment_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')

theorem norm_moment_sub_integral_le (hc : Continuous ω) (hf : ∀ ε > 0, HasBound ω ε B f)
    (hε : 0 < ε) (hθ : IsSmooth ω ε θ) {a : K} {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y, ‖(a + ω y) ^ n - θ y‖ ≤ δ) :
    ‖moment n (expSeries a * f) - integral ω θ f‖ ≤ B * δ := by
  obtain ⟨R, h0, hR⟩ := (isCompact_range (hc.const_add a)).isBounded.exists_pos_norm_le
  have hη : 0 < min ε (min R (δ / R ^ n * R)) := by positivity
  refine (hf _ hη).norm_moment_sub_integral_le hη (hθ.mono (min_le_left _ _))
    (fun y => hR _ ⟨y, rfl⟩) (by simp) ?_ h
  rw [← le_div_iff₀ (by positivity), div_le_iff₀ h0]
  simp

theorem eq_zero_of_integral_indicator (hc : Continuous ω) (hf : ∀ ε > 0, HasBound ω ε B f)
    (h : ∀ ε > 0, ∀ t, integral ω (fun y => if ‖ω y - ω t‖ ≤ ε then 1 else 0) f = 0) : f = 0 := by
  have hsmall (ε : ℝ) (hε : ε ∈ Set.Ioc 0 1) : HasBound ω 1 (B * ε) f := by
    obtain ⟨hε, h1⟩ := hε
    have hB := mul_nonneg (hf ε hε).nonneg hε.le
    obtain ⟨T, hcov, hsep⟩ := exists_net hc hε
    obtain ⟨g, hg, rfl⟩ := (hf ε hε).exists_sum_eq hcov
    refine hasBound_sum zero_le_one hB fun t ht => MomentBound.hasBound_expSeries_mul ?_ ω t
    rintro (_ | n)
    · have h0 := h ε hε t
      rw [integral_sum_expSeries_mul hε (isSmooth_indicator ω ε _) (fun t => t) fun t _ => hg t,
        Finset.sum_eq_single_of_mem t ht fun u hu hut => by simp [mt (hsep u hu t ht) hut]] at h0
      have h0 : constantCoeff (g t) = 0 := by simpa [hε.le] using h0
      simpa [h0] using hB
    · refine (hg t _).trans ?_
      rw [one_pow, pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le h1) hB
  exact tendsto_const_nhds_iff.1 (tendsto_zero_of_hasBound (l := 𝓝[>] (0 : ℝ)) hc zero_le_one
    (eventually_of_mem (Ioc_mem_nhdsGT one_pos) hsmall)
    (((continuous_const_mul B).tendsto' 0 0 (mul_zero B)).mono_left nhdsWithin_le_nhds))

end MainClauses.AnabelianReciprocity.ProP.Two.Laplace
