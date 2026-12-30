import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.ConvexHull
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Weyl
import Gln.AnabelianGeometry.TeichmullerForms.Theta.States.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {p : ℕ} [Fact p.Prime] {U V X Y I : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] {F G : X → U → ℂ}

theorem isNilFamily_const {c : X → ℂ} (h : Bounded c) : IsNilFamily p fun x (_ : U) => c x :=
  ⟨fun _ => ⟨0, isNilsequence_const _⟩, h.imp fun _ h x _ => h x, .of_forall fun _ _ _ => rfl⟩

theorem IsNilFamily.reindex (hF : IsNilFamily p F) (i : Y → X) : IsNilFamily p fun z => F (i z) :=
  ⟨fun _ => hF.nil _, hF.bounded.imp fun _ h _ => h _, hF.periodic.mono fun _ h _ => h _⟩

theorem IsNilFamily.mul (hF : IsNilFamily p F) (hG : IsNilFamily p G) : IsNilFamily p fun x y => F x y * G x y :=
  ⟨fun x => ⟨_, (hF.nil x).choose_spec.mul (hG.nil x).choose_spec⟩,
    ⟨_, fun x y => norm_mul_le_of_le (hF.bounded.choose_spec x y) (hG.bounded.choose_spec x y)⟩,
    (hF.periodic.and hG.periodic).mono fun _ h x => (h.1 x).mul (h.2 x)⟩

theorem IsNilFamily.prod {s : Finset I} {F : I → X → U → ℂ} (h : ∀ i ∈ s, IsNilFamily p (F i)) :
    IsNilFamily p fun x y => ∏ i ∈ s, F i x y := by
  simpa only [Finset.prod_fn] using
    Finset.prod_induction F (IsNilFamily p) (fun _ _ => .mul) (isNilFamily_const (bounded_const 1)) h

theorem IsNilFamily.star (hF : IsNilFamily p F) : IsNilFamily p fun x y => conj (F x y) :=
  ⟨fun x => ⟨_, (hF.nil x).choose_spec.star⟩, by simpa using hF.bounded,
    hF.periodic.mono fun _ h x => (h x).comp _⟩

theorem IsNilFamily.comp [FiniteDimensional ℚ_[p] V] (hF : IsNilFamily p F) (f : V →ₗ[ℚ_[p]] U) :
    IsNilFamily p fun x y => F x (f y) :=
  ⟨fun x => ⟨_, (hF.nil x).choose_spec.comp f⟩, hF.bounded.imp fun _ h _ _ => h _ _,
    ((f.continuous_of_finiteDimensional.tendsto' 0 0 f.map_zero).eventually hF.periodic).mono
      fun _ h x y => by simpa only [map_add] using h x (f y)⟩

theorem IsNilFamily.translate (hF : IsNilFamily p F) (a : X → U) : IsNilFamily p fun x y => F x (y + a x) :=
  ⟨fun x => ⟨_, (hF.nil x).choose_spec.translate _⟩, hF.bounded.imp fun _ h _ _ => h _ _,
    hF.periodic.mono fun _ h x => (h x).add_const _⟩

theorem IsNilFamily.sumElim {G : Y → U → ℂ} (hF : IsNilFamily p F) (hG : IsNilFamily p G) :
    IsNilFamily p (Sum.elim F G) :=
  let ⟨C, hC⟩ := hF.bounded
  let ⟨D, hD⟩ := hG.bounded
  ⟨Sum.forall.2 ⟨hF.nil, hG.nil⟩,
    ⟨max C D, Sum.forall.2 ⟨fun _ _ => le_max_of_le_left (hC _ _), fun _ _ => le_max_of_le_right (hD _ _)⟩⟩,
    (hF.periodic.and hG.periodic).mono fun _ h => Sum.forall.2 h⟩

theorem IsNilFamily.areMixtures [TopologicalSpace Y] [CompactSpace Y] {g : Y → U → ℂ} (hg : IsNilFamily p g)
    (hc : Continuous g) (h : ∀ x a, (fun y => F x (y + a)) ∈ closure (convexHull ℝ (Set.range g))) :
    AreMixtures p F :=
  ⟨_, isCompact_range hc, by simpa only [Set.apply_rangeSplitting] using hg.reindex (Set.rangeSplitting g), h⟩

theorem areMixtures_const {c : X → ℂ} (h : Bounded c) : AreMixtures p fun x (_ : U) => c x :=
  let ⟨C, hC⟩ := h
  (isNilFamily_const (c := ((↑) : Metric.closedBall (0 : ℂ) C → ℂ))
    ⟨C, fun z => mem_closedBall_zero_iff.1 z.2⟩).areMixtures (by fun_prop)
    fun x _ => subset_hull _ ⟨⟨c x, mem_closedBall_zero_iff.2 (hC x)⟩, rfl⟩

theorem AreMixtures.reindex (hF : AreMixtures p F) (i : Y → X) : AreMixtures p fun z => F (i z) :=
  let ⟨K, hK, hn, h⟩ := hF; ⟨K, hK, hn, fun _ => h _⟩

theorem AreMixtures.isMixture (hF : AreMixtures p F) (x : X) : IsMixture p (F x) := hF.reindex fun _ => x

theorem AreMixtures.translate (hF : AreMixtures p F) (a : X → U) : AreMixtures p fun x y => F x (y + a x) :=
  let ⟨K, hK, hn, h⟩ := hF; ⟨K, hK, hn, fun x b => by simpa only [add_assoc] using h x (b + a x)⟩

theorem AreMixtures.of_mem_closure (hF : AreMixtures p F) {G : Y → U → ℂ}
    (h : ∀ z, G z ∈ closure (convexHull ℝ (Set.range F))) : AreMixtures p G :=
  let ⟨K, hK, hn, hF⟩ := hF
  ⟨K, hK, hn, fun z a => map_mem_hull (h z) (fun _ => .id ℝ ℂ) (· + a) (Set.forall_mem_range.2 (hF · a))⟩

theorem AreMixtures.mul (hF : AreMixtures p F) (hG : AreMixtures p G) :
    AreMixtures p fun x y => F x y * G x y := by
  obtain ⟨K, hK, hn, h⟩ := hF
  obtain ⟨K', hK', hn', h'⟩ := hG
  rw [isCompact_iff_compactSpace] at hK hK'
  exact ((hn.reindex Prod.fst).mul (hn'.reindex Prod.snd)).areMixtures
    (continuous_subtype_val.fst'.mul continuous_subtype_val.snd') fun x a =>
      map_mem_hull (h' x a) (fun y => .mul ℝ ℂ (F x (y + a))) id fun g hg =>
        map_mem_hull (h x a) (fun y => (ContinuousLinearMap.mul ℝ ℂ).flip (g y)) id fun f hf =>
          subset_hull _ ⟨(⟨f, hf⟩, ⟨g, hg⟩), rfl⟩

theorem AreMixtures.sumElim {G : Y → U → ℂ} (hF : AreMixtures p F) (hG : AreMixtures p G) :
    AreMixtures p (Sum.elim F G) := by
  obtain ⟨K, hK, hn, h⟩ := hF
  obtain ⟨K', hK', hn', h'⟩ := hG
  rw [isCompact_iff_compactSpace] at hK hK'
  refine (hn.sumElim hn').areMixtures (continuous_subtype_val.sumElim continuous_subtype_val) ?_
  rw [Set.Sum.elim_range, Subtype.range_coe, Subtype.range_coe]
  exact Sum.forall.2 ⟨fun x a => closure_mono (convexHull_mono Set.subset_union_left) (h x a),
    fun x a => closure_mono (convexHull_mono Set.subset_union_right) (h' x a)⟩

theorem AreMixtures.add (hF : AreMixtures p F) (hG : AreMixtures p G) :
    AreMixtures p fun x y => F x y + G x y := by
  have := (hF.sumElim hG).of_mem_closure (G := fun x => (2⁻¹ : ℝ) • F x + (2⁻¹ : ℝ) • G x) fun x =>
    convex_hull (Set.range (Sum.elim F G)) (subset_hull _ (Set.mem_range_self (Sum.inl x)))
      (subset_hull _ (Set.mem_range_self (Sum.inr x))) (by norm_num) (by norm_num) (by norm_num)
  simpa [mul_add] using (areMixtures_const (bounded_const 2)).mul this

theorem AreMixtures.sum {s : Finset I} {F : I → X → U → ℂ} (h : ∀ i ∈ s, AreMixtures p (F i)) :
    AreMixtures p fun x y => ∑ i ∈ s, F i x y := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction F (AreMixtures p) (fun _ _ => .add) (areMixtures_const (bounded_const 0)) h

theorem AreMixtures.prod {s : Finset I} {F : I → X → U → ℂ} (h : ∀ i ∈ s, AreMixtures p (F i)) :
    AreMixtures p fun x y => ∏ i ∈ s, F i x y := by
  simpa only [Finset.prod_fn] using
    Finset.prod_induction F (AreMixtures p) (fun _ _ => .mul) (areMixtures_const (bounded_const 1)) h

theorem AreMixtures.star (hF : AreMixtures p F) : AreMixtures p fun x y => conj (F x y) := by
  obtain ⟨K, hK, hn, h⟩ := hF
  rw [isCompact_iff_compactSpace] at hK
  exact hn.star.areMixtures continuous_subtype_val.star fun x a =>
    map_mem_hull (h x a) (fun _ => Complex.conjCLE.toContinuousLinearMap) id fun f hf => subset_hull _ ⟨⟨f, hf⟩, rfl⟩

theorem AreMixtures.comp [FiniteDimensional ℚ_[p] V] (hF : AreMixtures p F) (f : V →ₗ[ℚ_[p]] U) :
    AreMixtures p fun x y => F x (f y) := by
  obtain ⟨K, hK, hn, h⟩ := hF
  rw [isCompact_iff_compactSpace] at hK
  refine (hn.comp f).areMixtures (continuous_pi fun y => (continuous_apply (f y)).comp continuous_subtype_val)
    fun x a => ?_
  simp only [map_add]
  exact map_mem_hull (h x (f a)) (fun _ => .id ℝ ℂ) f fun g hg => subset_hull _ ⟨⟨g, hg⟩, rfl⟩

theorem AreMixtures.bounded (hF : AreMixtures p F) : ∃ C, ∀ x y, ‖F x y‖ ≤ C :=
  let ⟨_, _, hn, h⟩ := hF
  hn.bounded.imp fun C hC x y => by simpa using norm_le_of_mem_hull (h x 0) fun g hg => hC ⟨g, hg⟩ y

theorem AreMixtures.periodic (hF : AreMixtures p F) : ∀ᶠ a in 𝓝 0, ∀ x, Function.Periodic (F x) a := by
  obtain ⟨K, -, hn, h⟩ := hF
  filter_upwards [hn.periodic] with a ha x y
  simpa using hull_subset (s := {g | g (y + a) = g y}) (fun g hg => ha ⟨g, hg⟩ y)
    (fun f (hf : _ = _) g (hg : _ = _) _ _ _ _ _ => by simp [hf, hg])
    (isClosed_eq (continuous_apply _) (continuous_apply _)) (h x 0)

theorem AreMixtures.of_dominated (hF : AreMixtures p F) {G : Y → U → ℂ}
    (h : ∀ z (s : Finset U) (c : U → ℂ), (∀ x, ‖∑ y ∈ s, c y * F x y‖ ≤ 1) → ‖∑ y ∈ s, c y * G z y‖ ≤ 1) :
    AreMixtures p G := by
  have h₀ : AreMixtures p fun (q : {t : ℂ // ‖t‖ = 1} × X) y => q.1.1 * F q.2 y :=
    (areMixtures_const ⟨1, fun q => q.1.2.le⟩).mul (hF.reindex Prod.snd)
  refine (h₀.sumElim (areMixtures_const (X := Unit) (bounded_const 0))).of_mem_closure fun z => ?_
  by_contra hn
  obtain ⟨s, c, u, h₁, h₂⟩ := exists_separating_sum (convex_hull _) isClosed_closure hn
  have hu : 0 < u := by simpa using h₁ _ (subset_hull _ ⟨.inr (), rfl⟩)
  have key (f : U → ℂ) : ‖∑ y ∈ s, c y / u * f y‖ ≤ 1 ↔ ‖∑ y ∈ s, c y * f y‖ ≤ u := by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, norm_div, Complex.norm_of_nonneg hu.le, div_le_one hu]
  refine h₂.not_ge ((Complex.re_le_norm _).trans ((key _).1 (h z s _ fun x => (key _).2 ?_)))
  obtain ⟨t, ht, he⟩ := Complex.exists_norm_eq_mul_self (∑ y ∈ s, c y * F x y)
  simpa only [Sum.elim_inl, mul_left_comm _ t, ← Finset.mul_sum, ← he, Complex.ofReal_re] using
    (h₁ _ (subset_hull _ ⟨.inl (⟨t, ht⟩, x), rfl⟩)).le

theorem AreMixtures.integrals [MeasurableSpace X] (hF : AreMixtures p F) (μ : Y → Measure X)
    [∀ z, IsFiniteMeasure (μ z)] (hμ : Bounded fun z => (μ z).real Set.univ)
    (hm : ∀ z y, AEStronglyMeasurable (F · y) (μ z)) : AreMixtures p fun z y => ∫ x, F x y ∂μ z := by
  obtain ⟨C, hC⟩ := hF.bounded
  obtain ⟨D, hD, hμ⟩ := hμ.exists_pos
  refine ((areMixtures_const (bounded_const (D : ℂ))).mul hF).of_dominated fun z s c h => ?_
  simp only [mul_left_comm _ (D : ℂ), ← Finset.mul_sum, norm_mul, Complex.norm_of_nonneg hD.le,
    ← le_div_iff₀' hD] at h
  simp only [← integral_const_mul]
  rw [← integral_finsetSum s fun y _ => (Integrable.of_bound (hm z y) C (.of_forall (hC · y))).const_mul _]
  refine (norm_integral_le_of_norm_le_const (.of_forall h)).trans ?_
  rw [one_div_mul_eq_div, div_le_one hD]
  exact (Real.le_norm_self _).trans (hμ z)

theorem AreMixtures.integral [MeasurableSpace X] (hF : AreMixtures p F) (μ : Measure X) [IsFiniteMeasure μ]
    (hm : ∀ y, AEStronglyMeasurable (F · y) μ) : IsMixture p fun y => ∫ x, F x y ∂μ :=
  hF.integrals (fun _ => μ) (bounded_const _) fun _ => hm

variable {S Z : Set U}

theorem IsMixtureSupport.preimage [FiniteDimensional ℚ_[p] V] (h : IsMixtureSupport p S) (f : V →ₗ[ℚ_[p]] U)
    (a : U) : IsMixtureSupport p {y | f y + a ∈ S} :=
  let ⟨F, hF, ⟨c, hc, h₁⟩, h₂⟩ := h
  ⟨fun y => F (f y + a), (AreMixtures.translate hF fun _ => a).comp f, ⟨c, hc, fun _ => h₁ _⟩, fun _ => h₂ _⟩

theorem IsMixtureSupport.limit (h : IsMixtureSupport p S) (hZ : IsLimitOfTranslates Z S) :
    IsMixtureSupport p Z := by
  obtain ⟨F, hF, ⟨c, hc, h₁⟩, h₂⟩ := h
  obtain ⟨t, ht⟩ := hZ
  simp only [add_comm (t _)] at ht
  have ⟨K, hK, _, h⟩ := hF
  obtain ⟨G, -, hG⟩ := (isCompact_hull hK).exists_mapClusterPt_of_frequently (l := atTop)
    (.of_forall fun i => h () (t i))
  refine ⟨G, ((AreMixtures.reindex hF fun _ : ℕ => ()).translate t).of_mem_closure fun _ => ?_,
    ⟨c, hc, fun y hy => ?_⟩, fun y hy => ?_⟩
  · exact isClosed_closure.mem_of_mapClusterPt hG (.of_forall fun i => subset_hull _ ⟨i, rfl⟩)
  · exact IsClosed.mem_of_mapClusterPt (s := {g : U → ℂ | c ≤ ‖g y‖}) (isClosed_le continuous_const (by fun_prop)) hG
      ((ht y).mono fun i hi => h₁ _ (hi.2 hy))
  · exact IsClosed.mem_of_mapClusterPt (s := {g : U → ℂ | g y = 0}) (isClosed_eq (by fun_prop) continuous_const) hG
      ((ht y).mono fun i hi => h₂ _ (hi.not.2 hy))

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
