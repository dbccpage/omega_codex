import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CellRearrangement
open MeasureTheory Filter Topology Function
noncomputable section
namespace SymplecticTransfer.HeightsAndSections
def LocallyUniformlySummable {ι X : Type} [TopologicalSpace X] (F : ι → X → ℝ) : Prop :=
  ∃ S, TendstoLocallyUniformly (fun (s : Finset ι) x => ∑ i ∈ s, F i x) S atTop
def LocallyUniformTails {ι X : Type} [TopologicalSpace X] (F : ι → X → ℝ) : Prop :=
  ∀ ε > 0, ∀ x, ∃ U ∈ 𝓝 x, ∃ s0 : Finset ι, ∀ t, Disjoint t s0 → ∀ y ∈ U, ∑ i ∈ t, F i y ≤ ε
section
variable {ι κ X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
theorem LocallyUniformlySummable.lt {F : ι → X → ℝ} (h : LocallyUniformlySummable F) : LocallyUniformTails F := by
  classical
  obtain ⟨S, h⟩ := h
  rw [Metric.tendstoLocallyUniformly_iff] at h
  intro ε hε x
  obtain ⟨U, hU, h⟩ := h (ε / 2) (by positivity) x
  obtain ⟨s0, h⟩ := eventually_atTop.1 h
  refine ⟨U, hU, s0, fun t ht y hy => ?_⟩
  have h1 := h s0 le_rfl y hy
  have h2 := h (t ∪ s0) Finset.subset_union_right y hy
  rw [Finset.sum_union ht] at h2
  rw [Real.dist_eq, abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]
theorem LocallyUniformTails.summable {F : ι → X → ℝ} (h : LocallyUniformTails F) (h0 : ∀ i x, 0 ≤ F i x) (x) : Summable (F · x) := by
  classical
  obtain ⟨U, hU, s0, h⟩ := h 1 one_pos x
  refine summable_of_sum_le (c := 1 + ∑ i ∈ s0, F i x) (h0 · x) fun s => ?_
  rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s) (s₂ := s0))]
  refine add_le_add (h _ ?_ x (mem_of_mem_nhds hU))
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ => h0 i x)
  rw [Finset.disjoint_left]; intro a ha hb; simp [hb] at ha
theorem LocallyUniformTails.lu {F : ι → X → ℝ} (h : LocallyUniformTails F) (h0 : ∀ i x, 0 ≤ F i x) : LocallyUniformlySummable F := by
  classical
  refine ⟨fun x => ∑' i, F i x, Metric.tendstoLocallyUniformly_iff.2 fun ε hε x => ?_⟩
  obtain ⟨U, hU, s0, h'⟩ := h (ε / 2) (by positivity) x
  refine ⟨U, hU, eventually_atTop.2 ⟨s0, fun s hs y hy => ?_⟩⟩
  have sm := h.summable h0 y
  rw [← sm.sum_add_tsum_compl (s := s), Real.dist_eq, add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg fun _ => h0 _ _)]
  refine lt_of_le_of_lt (b := ε / 2) ?_ (by linarith)
  refine Real.tsum_le_of_sum_le (fun _ => h0 _ _) fun t => ?_
  have := h' (t.map (Embedding.subtype _)) ?_ y hy
  · simpa using this
  · rw [Finset.disjoint_left]; intro a ha hb
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact b.2 (hs hb)
theorem LocallyUniformTails.comp {F : ι → X → ℝ} (h : LocallyUniformTails F) {G : κ → Y → ℝ} (e : κ → ι) (he : Injective e)
    (φ : Y → X) (hφ : Continuous φ) (hG : ∀ k y, G k y ≤ F (e k) (φ y)) : LocallyUniformTails G := by
  classical
  intro ε hε y
  obtain ⟨U, hU, s0, h⟩ := h ε hε (φ y)
  refine ⟨φ ⁻¹' U, hφ.continuousAt hU, s0.preimage e he.injOn, fun t ht z hz => ?_⟩
  refine (Finset.sum_le_sum fun k _ => hG k z).trans ?_
  have := h (t.map ⟨e, he⟩) ?_ _ hz
  · simpa using this
  · rw [Finset.disjoint_left] at ht ⊢; intro a ha hb
    obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 ha
    exact ht hb' (Finset.mem_preimage.2 hb)
theorem LocallyUniformTails.add {F G : ι → X → ℝ} (h : LocallyUniformTails F) (h' : LocallyUniformTails G) : LocallyUniformTails fun i x => F i x + G i x := by
  classical
  intro ε hε x
  obtain ⟨U, hU, s0, h⟩ := h (ε / 2) (by positivity) x
  obtain ⟨U', hU', s0', h'⟩ := h' (ε / 2) (by positivity) x
  refine ⟨U ∩ U', inter_mem hU hU', s0 ∪ s0', fun t ht y hy => ?_⟩
  rw [Finset.disjoint_union_right] at ht
  rw [Finset.sum_add_distrib]
  linarith [h t ht.1 y hy.1, h' t ht.2 y hy.2]
theorem LocallyUniformTails.smul {F : ι → X → ℝ} (h : LocallyUniformTails F) {c : ℝ} (hc : 0 ≤ c) : LocallyUniformTails fun i x => c * F i x := by
  intro ε hε x
  obtain ⟨U, hU, s0, h⟩ := h (ε / (c + 1)) (by positivity) x
  refine ⟨U, hU, s0, fun t ht y hy => ?_⟩
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (h t ht y hy) hc).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
theorem LocallyUniformTails.zero : LocallyUniformTails fun (_ : ι) (_ : X) => 0 := fun ε hε x =>
  ⟨_, univ_mem, ∅, fun _ _ _ _ => by simpa using hε.le⟩
end
theorem hfs {ι M : Type} [One M] {f : ι → M} (h : ∀ᶠ i in cofinite, f i = 1) : HasFiniteMulSupport f :=
  eventually_cofinite.1 h
theorem fp_mul {ι M : Type} [CommMonoid M] {f g : ι → M} (hf : ∀ᶠ i in cofinite, f i = 1)
    (hg : ∀ᶠ i in cofinite, g i = 1) : ∏ᶠ i, f i * g i = (∏ᶠ i, f i) * ∏ᶠ i, g i :=
  finprod_mul_distrib (hfs hf) (hfs hg)
theorem fp_norm {ι : Type} {f : ι → ℂ} (hf : ∀ᶠ i in cofinite, f i = 1) :
    ‖∏ᶠ i, f i‖ = ∏ᶠ i, ‖f i‖ := map_finprod (normHom : ℂ →*₀ ℝ) (hfs hf)
theorem fp_cpow {ι : Type} {f : ι → ℝ} (hf : ∀ᶠ i in cofinite, f i = 1) (h0 : ∀ i, 0 ≤ f i) (s : ℂ) :
    ∏ᶠ i, (f i : ℂ) ^ s = ((∏ᶠ i, f i : ℝ) : ℂ) ^ s := by
  classical
  have h1 : (mulSupport f).Finite := hfs hf
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := h1.toFinset) (by
      intro i hi; simp only [Set.Finite.coe_toFinset]; intro e; exact hi (by simp [e])),
    finprod_eq_prod _ h1]
  induction h1.toFinset using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (h0 a) (Finset.prod_nonneg fun i _ => h0 i)]
theorem fp_rpow {ι : Type} {f : ι → ℝ} (hf : ∀ᶠ i in cofinite, f i = 1) (h0 : ∀ i, 0 ≤ f i) (s : ℝ) :
    ∏ᶠ i, f i ^ s = (∏ᶠ i, f i) ^ s := by
  have h1 : (mulSupport f).Finite := hfs hf
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := h1.toFinset) (by
      intro i hi; simp only [Set.Finite.coe_toFinset]; intro e; exact hi (by simp [e])),
    finprod_eq_prod _ h1, Real.finsetProd_rpow _ _ fun i _ => h0 i]
theorem fp_off {ι M : Type} [CommMonoid M] {f : ι → M} (T : Finset ι) (h : ∀ i ∉ T, f i = 1) :
    ∏ᶠ i, f i = ∏ i ∈ T, f i :=
  finprod_eq_prod_of_mulSupport_subset _ fun i hi => by_contra fun h' => hi (h i h')
theorem ev_off {ι : Type} (T : Finset ι) : ∀ᶠ i in cofinite, i ∉ T := T.eventually_cofinite_notMem
theorem fp_cont {ι : Type} {f : ι → ℝ → ℂ} (hf : ∀ᶠ i in cofinite, ∀ τ, f i τ = 1)
    (hc : ∀ i, Continuous (f i)) : Continuous fun τ => ∏ᶠ i, f i τ := by
  have h1 := eventually_cofinite.1 hf
  have : (fun τ => ∏ᶠ i, f i τ) = fun τ => ∏ i ∈ h1.toFinset, f i τ :=
    funext fun τ => fp_off _ fun i hi => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hi; exact hi τ
  rw [this]; exact continuous_finsetProd _ fun i _ => hc i
theorem tprod_continuous_and_bounded {ι : Type} {l : ι → ℝ → ℂ} {u : ι → ℝ} (hu : Summable u) (hc : ∀ i, Continuous (l i))
    (h : ∀ i τ, ‖l i τ - 1‖ ≤ u i) :
    Continuous (fun τ => ∏' i, l i τ) ∧ ∃ C, ∀ τ, ‖∏' i, l i τ‖ ≤ C := by
  have u0 : ∀ i, 0 ≤ u i := fun i => (norm_nonneg _).trans (h i 0)
  have hb : ∀ τ (s : Finset ι), ‖∏ i ∈ s, l i τ‖ ≤ Real.exp (∑' i, u i) := fun τ s => by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun i => Real.exp (u i)) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans ?_
    · have := norm_add_le (l i τ - 1) 1
      have := Real.add_one_le_exp (u i)
      simp only [sub_add_cancel, norm_one] at *
      linarith [h i τ]
    · rw [← Real.exp_sum]; exact Real.exp_le_exp.2 (hu.sum_le_tsum _ fun i _ => u0 i)
  have hm : ∀ τ, Multipliable fun i => l i τ := fun τ => by
    have := Complex.multipliable_one_add_of_summable (f := fun i => l i τ - 1)
      (.of_norm_bounded hu (h · τ))
    simpa using this
  refine ⟨?_, _, fun τ => le_of_tendsto' (Tendsto.norm (hm τ).hasProd) (hb τ)⟩
  have := Summable.hasProdLocallyUniformlyOn_one_add (f := fun i τ => l i τ - 1) (K := Set.univ)
    isOpen_univ hu (.of_forall fun i τ _ => h i τ) fun i => ((hc i).sub continuous_const).continuousOn
  simp only [add_sub_cancel] at this
  exact continuousOn_univ.1 (this.continuousOn
    (.of_forall fun s => (continuous_finsetProd _ fun i _ => hc i).continuousOn))
theorem exch {X : Type} [Countable X] (Φ : ℝ → X → ℂ) (hc : ∀ x, Continuous fun τ => Φ τ x) {K : ℝ}
    (hK : ∀ τ (s : Finset X), ∑ x ∈ s, ‖Φ τ x‖ ≤ K) {H : ℝ → ℂ} (hH : Integrable H) (c : ℂ) :
    ∑' x, c * ∫ τ, H τ * Φ τ x = c * ∫ τ, H τ * ∑' x, Φ τ x := by
  have := AdelicSymplecticBasics.cell_expand (I := Unit) (Y := Unit) (A := fun _ => X) (fun p => p.2.2)
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ e => by cases e; rfl) Φ hc (fun _ x _ => ⟨⟨(), (), x⟩, rfl⟩) hK hH c
  simpa using this
end SymplecticTransfer.HeightsAndSections
