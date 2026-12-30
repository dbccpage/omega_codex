import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Filter Topology BoundedContinuousFunction Set
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
variable {X Y : Type} {𝒜 : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
theorem int_bdd {a h : X → ℂ} (ha : Integrable a μ) (hh : AEStronglyMeasurable h μ) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C) :
    Integrable (fun x => a x * h x) μ := ha.mul_bdd hh (Eventually.of_forall hC)
theorem push_int {a : X → ℝ} (ha : Integrable a μ) {θ : X → Y} (hθ : Measurable θ) {h : Y → ℂ}
    (hh : Measurable h) {C : ℝ} (hC : ∀ y, ‖h y‖ ≤ C) :
    ∫ x, (a x : ℂ) * h (θ x) ∂μ = ∫ y, h y ∂(μ.withDensity fun x => (a x).toNNReal).map θ -
      ∫ y, h y ∂(μ.withDensity fun x => (-a x).toNNReal).map θ := by
  have m := (hh.comp hθ).aestronglyMeasurable (μ := μ)
  rw [integral_map hθ.aemeasurable hh.aestronglyMeasurable, integral_map hθ.aemeasurable hh.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul₀ ha.aemeasurable.real_toNNReal,
    integral_withDensity_eq_integral_smul₀ (f := fun x => (-a x).toNNReal) ha.aemeasurable.neg.real_toNNReal, ← integral_sub]
  · congr 1; funext x
    simp only [NNReal.smul_def, Complex.real_smul, Pi.neg_apply, ← sub_mul, ← Complex.ofReal_sub]
    congr 2; simp
  · simpa [NNReal.smul_def] using int_bdd (Integrable.ofReal (𝕜 := ℂ) ha.pos_part) m fun x => hC _
  · simpa [NNReal.smul_def] using int_bdd (Integrable.ofReal (𝕜 := ℂ) ha.neg_part) m fun x => hC _
theorem real_ext {a : X → ℝ} (ha : Integrable a μ) {θ : X → Y} (hθ : Measurable θ)
    {A : StarSubalgebra ℂ (Y →ᵇ ℂ)} (hA : (A.map (toContinuousMapStarₐ ℂ)).SeparatesPoints)
    (h : ∀ g ∈ A, ∫ x, (a x : ℂ) * g (θ x) ∂μ = 0) {k : Y → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ y, ‖k y‖ ≤ C) :
    ∫ x, (a x : ℂ) * k (θ x) ∂μ = 0 := by
  have : IsFiniteMeasure (μ.withDensity fun x => (a x).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal ha.2
  have : IsFiniteMeasure (μ.withDensity fun x => (-a x).toNNReal) :=
    isFiniteMeasure_withDensity_ofReal ha.neg.2
  rw [push_int ha hθ hk hC, ext_of_forall_mem_subalgebra_integral_eq_of_polish
    (P := (μ.withDensity fun x => (a x).toNNReal).map θ) (P' := (μ.withDensity fun x => (-a x).toNNReal).map θ)
    hA (fun g hg => ?_), sub_self]
  rw [← sub_eq_zero, ← push_int ha hθ g.continuous.measurable g.norm_coe_le_norm, h g hg]
theorem integral_mul_comp_eq_zero_of_separating {a : X → ℂ} (ha : Integrable a μ) {θ : X → Y} (hθ : Measurable θ)
    {A : StarSubalgebra ℂ (Y →ᵇ ℂ)} (hA : (A.map (toContinuousMapStarₐ ℂ)).SeparatesPoints)
    (h : ∀ g ∈ A, ∫ x, a x * g (θ x) ∂μ = 0) {k : Y → ℂ} (hk : Measurable k) {C : ℝ} (hC : ∀ y, ‖k y‖ ≤ C) :
    ∫ x, a x * k (θ x) ∂μ = 0 := by
  have hre : Integrable (fun x => (a x).re) μ := ha.re
  have him : Integrable (fun x => (a x).im) μ := ha.im
  have sp : ∀ {k : Y → ℂ}, Measurable k → ∀ {C : ℝ}, (∀ y, ‖k y‖ ≤ C) → ∀ c : ℂ,
      ∫ x, (((a x).re : ℂ) + c * (a x).im) * k (θ x) ∂μ =
      ∫ x, ((a x).re : ℂ) * k (θ x) ∂μ + c * ∫ x, ((a x).im : ℂ) * k (θ x) ∂μ := fun {k} hk _ hC c => by
    have m : AEStronglyMeasurable (fun x => k (θ x)) μ := (hk.comp hθ).aestronglyMeasurable
    rw [← integral_const_mul, ← integral_add (int_bdd (a := fun x => ((a x).re : ℂ)) hre.ofReal m fun _ => hC _)
      ((int_bdd (a := fun x => ((a x).im : ℂ)) him.ofReal m fun _ => hC _).const_mul c)]
    congr 1; funext x; ring
  have e : ∀ z : ℂ, (z.re : ℂ) + Complex.I * z.im = z := fun z => by rw [mul_comm, Complex.re_add_im]
  have both : ∀ g ∈ A, ∫ x, ((a x).re : ℂ) * g (θ x) ∂μ = 0 ∧ ∫ x, ((a x).im : ℂ) * g (θ x) ∂μ = 0 := fun g hg => by
    have h1 := sp g.continuous.measurable g.norm_coe_le_norm Complex.I
    have h2 := sp g.continuous.measurable g.norm_coe_le_norm (-Complex.I)
    simp only [e, h g hg] at h1
    have h3 : ∫ x, (((a x).re : ℂ) + -Complex.I * (a x).im) * g (θ x) ∂μ = 0 := by
      have := congrArg (starRingEnd ℂ) (h _ (star_mem hg))
      rw [← integral_conj, map_zero] at this
      rw [← this]; congr 1; funext x
      simp only [map_mul, BoundedContinuousFunction.coe_star, Pi.star_apply, RCLike.star_def, Complex.conj_conj]
      congr 1; apply Complex.ext <;> simp
    rw [h3] at h2
    constructor
    · linear_combination (-1 / 2 : ℂ) * (h1 + h2)
    · have : Complex.I * ∫ x, ((a x).im : ℂ) * g (θ x) ∂μ = 0 := by linear_combination (-1 / 2 : ℂ) * (h1 - h2)
      simpa using this
  have := sp hk hC Complex.I
  simp only [e] at this
  rw [this, real_ext hre hθ hA (fun g hg => (both g hg).1) hk hC,
    real_ext him hθ hA (fun g hg => (both g hg).2) hk hC]; simp
def Van (𝒜 : MeasurableSpace X) [mX : MeasurableSpace X] (μ : Measure X) (a : X → ℂ) : Prop :=
  ∀ E, MeasurableSet[𝒜] E → ∫ x in E, a x ∂μ = 0
theorem refine (h𝒜 : 𝒜 ≤ mX) {a : X → ℂ} (ha : Integrable a μ) {θ : X → Y} (hθ : Measurable θ)
    {A : StarSubalgebra ℂ (Y →ᵇ ℂ)} (hA : (A.map (toContinuousMapStarₐ ℂ)).SeparatesPoints)
    (h : ∀ g ∈ A, Van 𝒜 μ fun x => a x * g (θ x)) : Van (𝒜 ⊔ MeasurableSpace.comap θ inferInstance) μ a := by
  have hle : 𝒜 ⊔ MeasurableSpace.comap θ inferInstance ≤ mX := sup_le h𝒜 hθ.comap_le
  have bas : ∀ E B, MeasurableSet[𝒜] E → MeasurableSet B → ∫ x in E ∩ θ ⁻¹' B, a x ∂μ = 0 := fun E B hE hB => by
    have := integral_mul_comp_eq_zero_of_separating (μ := μ.restrict E) ha.restrict hθ hA (fun g hg => h g hg E hE) (k := B.indicator 1)
      (measurable_one.indicator hB) (C := 1) (fun y => by by_cases y ∈ B <;> simp [*])
    rw [← this, inter_comm, ← Measure.restrict_restrict (hθ hB), ← integral_indicator (hθ hB)]
    congr 1; funext x; by_cases θ x ∈ B <;> simp [*]
  intro E hE
  refine MeasurableSpace.induction_on_inter (m := 𝒜 ⊔ MeasurableSpace.comap θ inferInstance)
    (C := fun E _ => ∫ x in E, a x ∂μ = 0)
    (s := {S | ∃ E B, MeasurableSet[𝒜] E ∧ MeasurableSet B ∧ S = E ∩ θ ⁻¹' B}) ?_ ?_ (by simp) ?_ ?_ ?_ E hE
  · apply le_antisymm
    · refine sup_le (fun E hE => .basic _ ⟨E, univ, hE, .univ, by simp⟩) ?_
      rintro _ ⟨B, hB, rfl⟩; exact .basic _ ⟨univ, B, .univ, hB, by simp⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨E, B, hE, hB, rfl⟩
      exact ((le_sup_left : 𝒜 ≤ _) _ hE).inter ((le_sup_right : MeasurableSpace.comap θ _ ≤ _) _ ⟨B, hB, rfl⟩)
  · rintro _ ⟨E, B, hE, hB, rfl⟩ _ ⟨E', B', hE', hB', rfl⟩ -
    exact ⟨E ∩ E', B ∩ B', hE.inter hE', hB.inter hB', by ext; simp; tauto⟩
  · rintro _ ⟨E, B, hE, hB, rfl⟩; exact bas E B hE hB
  · intro t ht h0
    have h1 := bas univ univ .univ .univ
    have := integral_add_compl (hle _ ht) ha
    simp only [preimage_univ, inter_self, Measure.restrict_univ] at h1
    rw [h1, h0, zero_add] at this; exact this
  · intro f hd hm h0
    rw [integral_iUnion (fun i => hle _ (hm i)) hd ha.integrableOn]; simp [h0]
theorem upgrade (h𝒜 : 𝒜 ≤ mX) {T : Type} [TopologicalSpace T] [TopologicalSpace.PseudoMetrizableSpace T]
    [SecondCountableTopology T] [MeasurableSpace T] [BorelSpace T] {K : X → T → ℂ} {b : X → ℝ}
    (hb : Integrable b μ) (hK : ∀ x t, ‖K x t‖ ≤ b x) (hc : ∀ x, Continuous (K x))
    (hm : ∀ t, AEStronglyMeasurable (K · t) μ) (h : ∀ t, Van 𝒜 μ (K · t)) {γ : X → T}
    (hγ : Measurable[𝒜] γ) : Van 𝒜 μ fun x => K x (γ x) := by
  intro E hE
  obtain ⟨f, hf⟩ : StronglyMeasurable[𝒜] γ := hγ.stronglyMeasurable
  have hi : ∀ t, Integrable (K · t) μ := fun t => hb.mono' (hm t) (Eventually.of_forall fun x => hK x t)
  have ms : ∀ i t, MeasurableSet[𝒜] (f i ⁻¹' {t}) := fun i t => @SimpleFunc.measurableSet_fiber _ _ 𝒜 (f i) t
  have e : ∀ i, (fun x => K x (f i x)) = fun x => ∑ t ∈ @SimpleFunc.range _ _ 𝒜 (f i),
      (f i ⁻¹' {t}).indicator (K · t) x := fun i => by
    funext x
    rw [Finset.sum_eq_single (f i x) (fun t _ ht => indicator_of_notMem (by simpa using ht.symm) _)
      (fun hx => (hx (@SimpleFunc.mem_range_self _ _ 𝒜 (f i) x)).elim), indicator_of_mem (by simp)]
  have := tendsto_integral_of_dominated_convergence (μ := μ.restrict E) (F := fun i x => K x (f i x))
    (f := fun x => K x (γ x)) b (fun i => by
      rw [e]; exact (integrable_finsetSum _ fun t _ => ((hi t).indicator (h𝒜 _ (ms i t))).restrict).1)
    hb.restrict (fun i => Eventually.of_forall fun x => hK _ _)
    (Eventually.of_forall fun x => ((hc x).tendsto _).comp (hf x))
  refine tendsto_nhds_unique this (tendsto_const_nhds.congr fun i => ?_)
  rw [e, integral_finsetSum _ fun t _ => ((hi t).indicator (h𝒜 _ (ms i t))).restrict]
  refine (Finset.sum_eq_zero fun t _ => ?_).symm
  rw [integral_indicator (h𝒜 _ (ms i t)), Measure.restrict_restrict (h𝒜 _ (ms i t))]
  exact h t _ ((ms i t).inter hE)
def chA {T : Type} [AddCommGroup T] (χ : T → Y →ᵇ ℂ) (h0 : χ 0 = 1) (ha : ∀ s t, χ (s + t) = χ s * χ t)
    (hs : ∀ t, star (χ t) = χ (-t)) : StarSubalgebra ℂ (Y →ᵇ ℂ) where
  toSubalgebra := (Submodule.span ℂ (range χ)).toSubalgebra (h0 ▸ Submodule.subset_span ⟨0, rfl⟩) fun x y hx hy => by
    refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ Submodule.span ℂ (range χ)) ?_ (by simp) (by simp)
      (fun x y z _ _ _ h1 h2 => by rw [add_mul]; exact add_mem h1 h2)
      (fun x y z _ _ _ h1 h2 => by rw [mul_add]; exact add_mem h1 h2)
      (fun r x y _ _ h => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h)
      (fun r x y _ _ h => by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h) hx hy
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩; exact Submodule.subset_span ⟨s + t, ha s t⟩
  star_mem' := fun {x} hx => by
    refine Submodule.span_induction (p := fun x _ => star x ∈ Submodule.span ℂ (range χ)) ?_ (by simp)
      (fun x y _ _ h1 h2 => by rw [star_add]; exact add_mem h1 h2)
      (fun r x _ h => by rw [star_smul]; exact Submodule.smul_mem _ _ h) hx
    rintro _ ⟨t, rfl⟩; exact Submodule.subset_span ⟨-t, (hs t).symm⟩
theorem vanishing_sup_comap_of_characters (h𝒜 : 𝒜 ≤ mX) {a : X → ℂ} (ha : Integrable a μ) {θ : X → Y} (hθ : Measurable θ)
    {T : Type} [AddCommGroup T] (χ : T → Y →ᵇ ℂ) (h0 : χ 0 = 1) (had : ∀ s t, χ (s + t) = χ s * χ t)
    (hs : ∀ t, star (χ t) = χ (-t)) (sep : ∀ y y', y ≠ y' → ∃ t, χ t y ≠ χ t y')
    (h : ∀ t, Van 𝒜 μ fun x => a x * χ t (θ x)) : Van (𝒜 ⊔ MeasurableSpace.comap θ inferInstance) μ a := by
  refine refine h𝒜 ha hθ (A := chA χ h0 had hs) (fun y y' hy => ?_) fun g hg E hE => ?_
  · obtain ⟨t, ht⟩ := sep y y' hy
    exact ⟨_, ⟨_, ⟨χ t, Submodule.subset_span ⟨t, rfl⟩, rfl⟩, rfl⟩, ht⟩
  · have hi : ∀ g : Y →ᵇ ℂ, Integrable (fun x => a x * g (θ x)) (μ.restrict E) := fun g =>
      int_bdd ha.restrict (g.continuous.measurable.comp hθ).aestronglyMeasurable fun _ => g.norm_coe_le_norm _
    refine Submodule.span_induction (p := fun g _ => ∫ x in E, a x * (g : Y →ᵇ ℂ) (θ x) ∂μ = 0) ?_ (by simp)
      (fun x y _ _ h1 h2 => ?_) (fun r x _ h => ?_) hg
    · rintro _ ⟨t, rfl⟩; exact h t E hE
    · simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, mul_add]
      rw [integral_add (hi x) (hi y), h1, h2, add_zero]
    · simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, mul_left_comm _ r]
      rw [integral_const_mul, h, mul_zero]
end SymplecticTransfer.E5
