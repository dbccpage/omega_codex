import Gln.GaussianModel.MaassForms.Adelic.Measure.FundamentalDomain
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Arithmetic
open MeasureTheory Filter Topology Maass.Adelic.AdelicHaarMeasure
open scoped ENNReal Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
variable [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] {Λ : Subgroup G}

theorem isClosed_stable {s t : Set G} (m : MeasurableSet s) : IsClosed {x | ∀ᵐ g ∂ν, g * x ∈ s → g ∈ t} := by
  wlog fin : ν s ≠ ⊤ generalizing s
  · convert isClosed_iInter fun k => this (m.inter (measurableSet_spanningSets ν k))
      (measure_inter_ne_top_of_right_ne_top (measure_spanningSets_lt_top ν k).ne)
    ext x
    rw [Set.mem_iInter]
    exact ⟨fun h k => (show ∀ᵐ g ∂ν, g * x ∈ s → g ∈ t from h).mono fun g h p => h p.1, fun h => (ae_all_iff.2 h).mono fun g h p => h _ ⟨p, mem_spanningSetsIndex ν _⟩⟩
  refine isClosed_iff_frequently.2 fun x h => ?_
  have := tendsto_measure_symmDiff_preimage_nhds_zero ((ContinuousMap.curry ⟨fun p : G × G => p.2 * p.1, by fun_prop⟩).continuous.tendsto x)
    (.of_forall (measurePreserving_mul_right ν)) (measurePreserving_mul_right ν x) m.nullMeasurableSet fin
  exact ae_iff.2 <| nonpos_iff_eq_zero.1 <| ge_of_tendsto_of_frequently this <| h.mono fun y p => measure_mono_ae <|
    Eventually.mono p fun g p q => .inr ⟨(Classical.not_imp.1 q).1, mt p (Classical.not_imp.1 q).2⟩

theorem ergodic (N : Subgroup G) [N.Normal] (dense : Dense (N * Λ : Set G)) {s : Set G} (m : MeasurableSet s)
    (left : ∀ h ∈ N, ∀ᵐ g ∂ν, h * g ∈ s → g ∈ s) (right : ∀ γ ∈ Λ, ∀ g, g * γ ∈ s → g ∈ s) : (∀ᵐ g ∂ν, g ∈ s) ∨ ∀ᵐ g ∂ν, g ∉ s := by
  have c := isClosed_stable ν (t := s) m
  have flip (h) (k : h ∈ N) : ∀ᵐ g ∂ν, g * h ∈ s → g ∈ s := by
    have : ∀ᵐ x ∂ν, ∀ᵐ g ∂ν, g * h * x ∈ s → g * x ∈ s :=
      (Measure.ae_ae_comm (.imp (m.preimage (by fun_prop)) (m.preimage (by fun_prop)))).2 <| .of_forall fun g => by
        simpa [mul_assoc] using (measurePreserving_mul_left ν g).quasiMeasurePreserving.ae (left _ (‹N.Normal›.conj_mem h k g))
    simpa using (c.preimage (f := fun x => x⁻¹ * h * x) (by fun_prop)).closure_subset_iff.2
      (fun x p => by simpa [mul_assoc] using (measurePreserving_mul_right ν x⁻¹).quasiMeasurePreserving.ae p) (Measure.dense_of_ae this 1)
  have all (x) : ∀ᵐ g ∂ν, g * x ∈ s → g ∈ s :=
    c.closure_subset_iff.2 (Set.mul_subset_iff.2 fun h k γ l => (flip h k).mono fun g p q => p (right γ l _ (by rwa [mul_assoc]))) (dense x)
  have := (Measure.ae_ae_comm (μ := ν) (p := fun x g => g * x ∈ s → g ∈ s) (.imp (m.preimage (by fun_prop)) (m.preimage measurable_snd))).1 (.of_forall all)
  exact or_iff_not_imp_right.2 fun no => this.mono fun g p => by_contra fun q => no <| by
    simpa [q] using (measurePreserving_mul_left ν g⁻¹).quasiMeasurePreserving.ae p

variable [DiscreteTopology Λ] [MeasurableSpace (G ⧸ Λ)] [BorelSpace (G ⧸ Λ)]

local instance instCountableSubtypeMemSubgroup : Countable Λ := countable_of_Lindelof_of_discrete

variable (Λ) in
theorem exists_section : ∃ σ : G ⧸ Λ → G, MeasurableEmbedding σ ∧ ∀ x, ↑(σ x) = x := by
  have := polish (G := G)
  have : IsClosed (Λ : Set G) := Subgroup.isClosed_of_discreteTopology
  obtain ⟨T, t⟩ := exists_transversal Λ
  obtain ⟨σ, m, e, rfl⟩ := t.exists_section
  refine ⟨σ, .of_measurable_inverse ?_ t.measurable QuotientGroup.continuous_mk.measurable e, e⟩
  convert m
  exact BorelSpace.measurable_eq.trans (@BorelSpace.measurable_eq _ _ (_) (CosetSpace.borelSpace (N := Λ))).symm

variable (Λ) in
def sec : G ⧸ Λ → G := (exists_section Λ).choose

theorem measurableEmbedding_sec : MeasurableEmbedding (sec Λ) := (exists_section Λ).choose_spec.1
@[fun_prop] theorem measurable_sec : Measurable (sec Λ) := measurableEmbedding_sec.measurable
@[simp] theorem mk_sec (x) : ↑(sec Λ x) = x := (exists_section Λ).choose_spec.2 x

theorem standardBorel : StandardBorelSpace (G ⧸ Λ) := by
  have := polish (G := G)
  have m := measurableEmbedding_sec (Λ := Λ)
  have key {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] (e : X ≃ᵐ Y) : StandardBorelSpace X :=
    let _ := upgradeStandardBorel Y
    let _ := TopologicalSpace.induced e inferInstance
    ⟨_, e.measurableEmbedding.borelSpace ⟨rfl⟩, e.toEquiv.polishSpace_induced⟩
  exact @key _ _ _ _ (@MeasurableSet.standardBorel G _ ⟨‹_›, ‹_›, this⟩ _ m.measurableSet_range) m.equivRange

theorem tsum_coset (f : G → ℝ≥0∞) {x y : G} (e : (x : G ⧸ Λ) = y) : ∑' γ : Λ, f (x * γ) = ∑' γ : Λ, f (y * γ) := by
  rw [← (Equiv.mulLeft (⟨_, QuotientGroup.eq.1 e⟩ : Λ)).tsum_eq]; simp [mul_assoc]

variable (μ μ' : Measure (G ⧸ Λ))

def lift : Measure G := .sum fun γ : Λ => μ.map (sec Λ · * γ)

theorem lintegral_lift {f : G → ℝ≥0∞} (m : Measurable f) : ∫⁻ g, f g ∂lift μ = ∫⁻ ω, ∑' γ : Λ, f (ω.out * γ) ∂μ := by
  simp only [fun ω : G ⧸ Λ => tsum_coset f ((QuotientGroup.out_eq' ω).trans (mk_sec ω).symm)]
  rw [lift, lintegral_sum_measure, lintegral_tsum fun _ => by fun_prop]
  exact tsum_congr fun γ => lintegral_map m (by fun_prop)

theorem lift_image (γ : Λ) {s} (m : MeasurableSet s) : lift μ ((sec Λ · * γ) '' s) = μ s := by
  have e (γ : Λ) : MeasurableEmbedding (sec Λ · * γ) := (measurableEmbedding_mulRight γ.1).comp measurableEmbedding_sec
  rw [lift, Measure.sum_apply_of_countable, tsum_eq_single γ fun δ ne => ?_, (e γ).map_apply, (e γ).injective.preimage_image]
  rw [(e δ).map_apply]
  refine measure_mono_null (fun x ⟨y, _, h⟩ => ne ?_) measure_empty
  obtain rfl : y = x := by simpa using congr((↑$h : G ⧸ Λ))
  simpa using h.symm

variable [IsProbabilityMeasure μ] [SMulInvariantMeasure G _ μ] [IsProbabilityMeasure μ'] [SMulInvariantMeasure G _ μ']

instance : SigmaFinite (lift μ) :=
  Measure.sigmaFinite_of_countable (Set.countable_range fun γ : Λ => (sec Λ · * γ) '' .univ)
    (Set.forall_mem_range.2 fun γ => by rw [lift_image μ γ .univ]; simp) <| Set.eq_univ_of_forall fun g =>
      ⟨_, ⟨⟨_, QuotientGroup.eq.1 (mk_sec (g : G ⧸ Λ))⟩, rfl⟩, g, trivial, by simp⟩

instance : (lift μ).IsMulLeftInvariant := ⟨fun g => Measure.ext_of_lintegral _ fun f m => by
  rw [lintegral_map m (by fun_prop), lintegral_lift μ m, lintegral_lift μ (by fun_prop), eq_comm,
    ← (measurePreserving_smul g μ).lintegral_comp_emb (measurableEmbedding_const_smul g)]
  simp only [← mul_assoc]
  exact lintegral_congr fun ω => tsum_coset f ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out Λ g ω).symm)⟩

theorem lift_eq (ν : Measure G) [SigmaFinite ν] [ν.IsMulLeftInvariant] : ν = ν ((sec Λ · * (1 : Λ)) '' .univ) • lift μ := by
  have := (lift_image μ 1 .univ).trans measure_univ
  simpa only [this, div_one] using measure_eq_div_smul ν (lift μ) (this.trans_ne one_ne_zero) (this.trans_ne ENNReal.one_ne_top)

theorem measure_unique : μ = μ' := Measure.ext fun s m => by
  rw [← lift_image μ 1 m, ← lift_image μ' 1 m, lift_eq μ (lift μ'), lift_image μ' 1 .univ]; simp

instance : (lift μ).IsHaarMeasure := by
  have e := lift_eq μ .haar
  generalize Measure.haar (G := G) _ = c at e
  obtain ⟨K, k, h⟩ := exists_compact_mem_nhds (1 : G)
  have p := (Measure.measure_pos_of_mem_nhds .haar h).ne'
  have q := k.measure_ne_top (μ := .haar)
  rw [e, Measure.smul_apply, smul_eq_mul] at p q
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior _ K k ⟨1, mem_interior_iff_mem_nhds.2 h⟩ (right_ne_zero_of_mul p)
    (ENNReal.lt_top_of_mul_ne_top_right q (left_ne_zero_of_mul p)).ne

theorem lift_preimage {s : Set (G ⧸ Λ)} : lift μ ((↑) ⁻¹' s) = 0 ↔ μ s = 0 := by
  have e (γ : Λ) : MeasurableEmbedding (sec Λ · * γ) := (measurableEmbedding_mulRight γ.1).comp measurableEmbedding_sec
  simp only [lift, Measure.sum_apply_eq_zero, (e _).map_apply, Set.preimage_preimage, QuotientGroup.mk_mul_of_mem _ (Subtype.prop _), mk_sec,
    Set.preimage_id', forall_const]

theorem ae_lift {p : G ⧸ Λ → Prop} : (∀ᵐ g : G ∂lift μ, p g) ↔ ∀ᵐ ω ∂μ, p ω := lift_preimage μ (s := {ω | ¬p ω})

theorem isOpenPosMeasure : μ.IsOpenPosMeasure :=
  ⟨fun _ o ne => (lift_preimage μ).not.1 ((o.preimage QuotientGroup.continuous_mk).measure_ne_zero _ (ne.preimage QuotientGroup.mk_surjective))⟩

theorem exists_measure {f : G → ℝ≥0∞} (m : Measurable f) (fin : ∫⁻ g, f g ∂ν < ⊤) (cover : ∀ g, 1 ≤ ∑' γ : Λ, f (γ * g)) :
    ∃ μ : Measure (G ⧸ Λ), IsProbabilityMeasure μ ∧ SMulInvariantMeasure G _ μ := by
  obtain ⟨T, t⟩ := exists_transversal Λ
  have d := t.fundamental ν
  have k : Measurable ((↑) : G → G ⧸ Λ) := QuotientGroup.continuous_mk.measurable
  have lt : ν T < ⊤ := by
    have := invInvariant ν
    rw [← lintegral_inv_eq_self, d.lintegral_eq_tsum'', ← Λ.equivOp.tsum_eq, ← lintegral_tsum fun γ => by exact (m.comp (measurable_mul_const _).inv).aemeasurable] at fin
    rw [← setLIntegral_one]
    refine (lintegral_mono fun g => (cover g⁻¹).trans ?_).trans_lt fin
    rw [← (Equiv.inv Λ).tsum_eq]
    exact ENNReal.tsum_le_tsum fun γ => (congrArg f (_root_.mul_inv_rev g γ)).ge
  have : SMulInvariantMeasure G (G ⧸ Λ) ((ν.restrict T).map (↑)) := ⟨fun g s ms => by
    have t' : Transversal Λ ((g * ·) ⁻¹' T) := ⟨t.measurable.preimage (by fun_prop), fun x => by simpa [mul_assoc] using t.meets (g * x),
      fun x p y q l => by simpa using t.unique _ p _ q (by simpa [mul_assoc])⟩
    rw [Measure.map_apply k ms, Measure.map_apply k (measurable_const_smul g ms), Measure.restrict_apply' t.measurable,
      Measure.restrict_apply' t.measurable, ← measure_preimage_mul ν g (_ ⁻¹' s ∩ T)]
    exact d.measure_set_eq (t'.fundamental ν) (k (measurable_const_smul g ms)) fun γ => Set.ext fun x =>
      .of_eq (congrArg (g • · ∈ s) (QuotientGroup.mk_mul_of_mem x γ.2))⟩
  refine ⟨(ν T)⁻¹ • (ν.restrict T).map (↑), ⟨?_⟩, inferInstance⟩
  simpa [Measure.map_apply k] using ENNReal.inv_mul_cancel (d.measure_ne_zero (NeZero.ne ν)) lt.ne

end ArthurParameters.Arithmetic
