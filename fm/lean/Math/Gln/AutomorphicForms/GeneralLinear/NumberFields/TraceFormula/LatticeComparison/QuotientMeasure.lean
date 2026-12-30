import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.Statement

open MeasureTheory Pointwise
open scoped ComplexConjugate ENNReal NNReal Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
variable {G G' Λ Λ' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LocallyCompactBorelGroup G']
  [Group Λ] [Countable Λ]

theorem haar_map {ν : G →* G'} {G₁ : Subgroup G} (o : Over ν G₁) (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    ((m.restrict G₁).map ν).IsHaarMeasure ∧ ((m.restrict G₁).map ν).IsMulRightInvariant := by
  have e : ∀ s, MeasurableSet s → ((m.restrict G₁).map ν) s = m ((G₁ : Set G) ∩ ν ⁻¹' s) := fun s hs => by
    rw [Measure.map_apply o.cont.measurable hs, Measure.restrict_apply' o.opn.measurableSet, Set.inter_comm]
  refine ⟨{ lt_top_of_isCompact := fun K hK => ?_, map_mul_left_eq_self := fun y => ?_, open_pos := fun U hU hn => ?_ }, ⟨fun y => ?_⟩⟩
  · rw [e _ hK.measurableSet]; exact (o.proper K hK).measure_lt_top
  · obtain ⟨x, hx, rfl⟩ := o.onto y
    ext s hs
    rw [Measure.map_apply (measurable_const_mul _) hs, e _ (measurable_const_mul _ hs), e _ hs, ← measure_preimage_mul m x (_ ∩ ν ⁻¹' s)]
    congr 1; ext g; simp [G₁.mul_mem_cancel_left hx]
  · obtain ⟨y, hy⟩ := hn
    obtain ⟨x, hx, rfl⟩ := o.onto y
    rw [e _ hU.measurableSet]
    exact (o.opn.inter (hU.preimage o.cont)).measure_ne_zero m ⟨x, hx, hy⟩
  · obtain ⟨x, hx, rfl⟩ := o.onto y
    ext s hs
    rw [Measure.map_apply (measurable_mul_const _) hs, e _ (measurable_mul_const _ hs), e _ hs, ← measure_preimage_mul_right m x (_ ∩ ν ⁻¹' s)]
    congr 1; ext g; simp [G₁.mul_mem_cancel_right hx]

theorem exact_in {j : Λ →* G} (inj : Function.Injective j) (d : Disc j) {K : Set G} (hK : IsCompact K) (cov : ∀ x, ∃ δ, j δ * x ∈ K) :
    ∃ D ⊆ K, Exact j D := by
  obtain ⟨e₀, me₀, ie₀⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated G
  obtain ⟨e, me, ie⟩ : ∃ e : G → ℝ, Measurable e ∧ Function.Injective e :=
    ⟨_, (measurableEmbedding_embeddingReal _).measurable.comp me₀, (measurableEmbedding_embeddingReal _).injective.comp ie₀⟩
  refine ⟨K ∩ ⋂ δ, {x | j δ * x ∈ K → e x ≤ e (j δ * x)}, Set.inter_subset_left, hK.measurableSet.inter (.iInter fun δ => ?_), fun g => ?_⟩
  · exact .imp (measurable_const_mul _ hK.measurableSet) (measurableSet_le me (me.comp (measurable_const_mul _)))
  · have f : {δ | j δ * g ∈ K}.Finite := d _ ((Homeomorph.mulRight g).isCompact_preimage.2 hK)
    obtain ⟨γ, hγ, min⟩ := Set.exists_min_image _ (fun δ => e (j δ * g)) f (cov g)
    refine ⟨γ, ⟨hγ, Set.mem_iInter.2 fun δ hδ => ?_⟩, fun γ' h' => ?_⟩
    · simpa [mul_assoc] using min (δ * γ) (by simpa [mul_assoc] using hδ)
    · have := Set.mem_iInter.1 h'.2 (γ * γ'⁻¹) (by simpa [mul_assoc] using hγ)
      exact inj (mul_right_cancel (ie (le_antisymm (by simpa [mul_assoc] using this) (min γ' h'.1))))

omit [Countable Λ] in
theorem fin_terms {j : Λ →* G} (d : Disc j) {K L T : Set G} (hK : IsCompact K) (hL : IsCompact L) (hT : IsCompact T) :
    ∃ S : Finset Λ, ∀ x ∈ K, ∀ y ∈ L, ∀ γ ∉ S, x⁻¹ * j γ * y ∉ T :=
  ⟨(d _ ((hK.mul hT).mul hL.inv)).toFinset, fun x hx y hy γ hγ h => hγ <| (Set.Finite.mem_toFinset _).2 <| by
    have := Set.mul_mem_mul (Set.mul_mem_mul hx h) (Set.inv_mem_inv.2 hy)
    simpa [mul_assoc] using this⟩

omit [Countable Λ] in
theorem sum_bdd {j : Λ →* G} (d : Disc j) {K T : Set G} (hK : IsCompact K) (hT : IsCompact T) {F : G → ℂ} {C : ℝ}
    (hC : ∀ t, ‖F t‖ ≤ C) (hF : ∀ t ∉ T, F t = 0) : ∃ C' : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K, ∑' γ, ‖F (x⁻¹ * j γ * y)‖ₑ ≤ C' := by
  obtain ⟨S, hS⟩ := fin_terms d hK hK hT
  refine ⟨S.card • C.toNNReal, fun x hx y hy => ?_⟩
  rw [tsum_eq_sum (s := S) fun γ hγ => by simp [hF _ (hS x hx y hy γ hγ)]]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal C) fun γ _ => ?_).trans_eq (by simp [ENNReal.ofReal])
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hC _)

def cor (m : Measure G) (h : G → ℂ) (p t : G) : ℂ := ∫ g, h g * conj (h (t * g * p)) ∂m

omit [TopologicalSpace G] [LocallyCompactBorelGroup G] in
theorem cor_ne {m : Measure G} {h : G → ℂ} {p t : G} (n : cor m h p t ≠ 0) : ∃ g, h g ≠ 0 ∧ h (t * g * p) ≠ 0 := by
  by_contra c
  refine n ((integral_congr_ae (.of_forall fun g => ?_)).trans (integral_zero G ℂ))
  by_contra c'
  exact c ⟨g, by simpa [not_or] using c'⟩

omit [Countable Λ] in
theorem trace_eq {j : Λ →* G} (d : Disc j) (m : Measure G) [m.IsHaarMeasure] (D : Set G) {h : G → ℂ} (c : Continuous h)
    (s : HasCompactSupport h) (p : G) : trace j m D h p = ∫ x in D, ∑' γ, cor m h p (x⁻¹ * j γ * x) ∂m := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  obtain ⟨S, hS⟩ := fin_terms d (isCompact_singleton (x := x)) (s.isCompact.image (f := fun g => x * g * p) (by fun_prop)) s.isCompact
  have z : ∀ g, h g ≠ 0 → ∀ γ ∉ S, h (x⁻¹ * j γ * x * g * p) = 0 := fun g hg γ hγ => by
    simpa only [mul_assoc] using image_eq_zero_of_notMem_tsupport (hS x rfl _ ⟨g, subset_tsupport _ hg, rfl⟩ γ hγ)
  dsimp only
  rw [tsum_eq_sum (s := S) fun γ hγ => by_contra fun n => let ⟨g, a, b⟩ := cor_ne n; b (z g a γ hγ)]
  unfold cor
  rw [← integral_finsetSum _ fun γ _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (by exact s.mul_right)]
  congr 1; ext g
  by_cases hg : h g = 0
  · simp [hg]
  · rw [← Finset.mul_sum, ker, tsum_eq_sum (s := S) fun γ hγ => by simpa [mul_assoc] using z g hg γ hγ]
    simp only [mul_assoc]

omit [Group Λ] in
theorem int_dist {X : Type} [MeasurableSpace X] (μ : Measure X) {Φ : Λ → X → ℂ} (mΦ : ∀ γ, Measurable (Φ γ)) :
    ∃ τ : Measure ℂ, (∀ c : ℂ → ℝ≥0∞, Measurable c → ∫⁻ z, c z ∂τ = ∫⁻ x, ∑' γ, c (Φ γ x) ∂μ) ∧
      (∫⁻ z, ‖z‖ₑ ∂τ ≠ ⊤ → ∫ x, ∑' γ, Φ γ x ∂μ = ∫ z in {0}ᶜ, z ∂τ) := by
  have a : ∀ c : ℂ → ℝ≥0∞, Measurable c → ∫⁻ z, c z ∂(Measure.sum fun γ => μ.map (Φ γ)) = ∑' γ, ∫⁻ x, c (Φ γ x) ∂μ := fun c hc => by
    simp only [lintegral_sum_measure, lintegral_map hc (mΦ _)]
  refine ⟨Measure.sum fun γ => μ.map (Φ γ), fun c hc => ?_, fun f => ?_⟩
  · rw [a c hc, lintegral_tsum fun γ => (hc.fun_comp (mΦ γ)).aemeasurable]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by simp), integral_sum_measure (f := fun z => z) ⟨aestronglyMeasurable_id, f.lt_top⟩,
      integral_tsum (fun γ => (mΦ γ).aestronglyMeasurable) (by rwa [← a _ measurable_enorm])]
    congr 1; ext γ
    exact (integral_map (mΦ γ).aemeasurable aestronglyMeasurable_id).symm

omit [Group Λ] in
theorem transfer [Countable Λ'] {X X' : Type} [MeasurableSpace X] [MeasurableSpace X'] (μ : Measure X) (μ' : Measure X') {Φ : Λ → X → ℂ}
    {Ψ : Λ' → X' → ℂ} (mΦ : ∀ γ, Measurable (Φ γ)) (mΨ : ∀ δ, Measurable (Ψ δ)) (f : ∫⁻ x, ∑' δ, ‖Ψ δ x‖ₑ ∂μ' ≠ ⊤)
    (e : ∀ c : ℂ → ℝ≥0∞, Measurable c → c 0 = 0 → ∫⁻ x, ∑' γ, c (Φ γ x) ∂μ = ∫⁻ x, ∑' δ, c (Ψ δ x) ∂μ') :
    ∫ x, ∑' γ, Φ γ x ∂μ = ∫ x, ∑' δ, Ψ δ x ∂μ' := by
  obtain ⟨τ, a, b⟩ := int_dist μ mΦ
  obtain ⟨τ', a', b'⟩ := int_dist μ' mΨ
  rw [b (by rwa [a _ measurable_enorm, e _ measurable_enorm enorm_zero]), b' (by rwa [a' _ measurable_enorm])]
  congr 1; ext s hs
  have ms : MeasurableSet (s ∩ {0}ᶜ) := hs.inter (measurableSet_singleton 0).compl
  have mc : Measurable ((s ∩ {0}ᶜ).indicator (1 : ℂ → ℝ≥0∞)) := measurable_one.indicator ms
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs, ← lintegral_indicator_one ms, ← lintegral_indicator_one ms, a _ mc, a' _ mc,
    e _ mc (by simp)]

end GeneralLinearForms.JacquetLanglandsSteinberg
