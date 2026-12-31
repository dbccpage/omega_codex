import Gln.GaussianModel.Foundations.Motives.Reductions.Curve

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Rules MeasureTheory Set Filter Topology

variable {Z : Flow} {ι κ γ : Type*} {f : Z → ι} {g : Z → κ} {ψ : Z → ℝ} {s : Finset ι} {U : ι → Set Z}

structure Stepwise (f : Z → ι) : Prop where
  finite : (range f).Finite
  ae : ∀ᵐ z, ∀ᶠ y in 𝓝 z, f y = f z

def cellOf (f : Z → ι) (i : ι) : Set Z := interior {z | f z = i}

theorem isOpen_cellOf (f : Z → ι) (i) : IsOpen (cellOf f i) := isOpen_interior

theorem eq_of_mem_cellOf {i z} (h : z ∈ cellOf f i) : f z = i := interior_subset (s := {z | f z = i}) h

structure IsPartition (ψ : Z → ℝ) (s : Finset ι) (U : ι → Set Z) : Prop where
  isOpen (i) : IsOpen (U i)
  disjoint : (s : Set ι).PairwiseDisjoint U
  ae : ∀ᵐ z, ψ z ≠ 0 → ∃ i ∈ s, z ∈ U i

namespace Stepwise

theorem const (i : ι) : Stepwise fun _ : Z => i := ⟨(finite_singleton i).subset range_const_subset, by simp⟩

theorem comp (h : Stepwise f) (F : ι → κ) : Stepwise fun z => F (f z) :=
  ⟨(h.finite.image F).subset (range_comp F f).le, h.ae.mono fun _ h => h.mono fun _ => congrArg F⟩

theorem prod (h : Stepwise f) (k : Stepwise g) : Stepwise fun z => (f z, g z) :=
  ⟨(h.finite.prod k.finite).subset (by rintro _ ⟨z, rfl⟩; simp), by
    filter_upwards [h.ae, k.ae] with z a b; filter_upwards [a, b] with y a b; rw [a, b]⟩

theorem map₂ (h : Stepwise f) (k : Stepwise g) (F : ι → κ → γ) : Stepwise fun z => F (f z) (g z) := (h.prod k).comp fun p => F p.1 p.2

theorem pi [Finite κ] {f : κ → Z → ι} (h : ∀ k, Stepwise (f k)) : Stepwise fun z k => f k z :=
  ⟨(Set.Finite.pi fun k => (h k).finite).subset (by rintro _ ⟨z, rfl⟩; simp),
    (ae_all_iff.2 fun k => (h k).ae).mono fun _ a => (eventually_all.2 a).mono fun _ => funext⟩

theorem precomp (h : Stepwise f) {e : Z → Z} (c : Continuous e) (m : Measure.QuasiMeasurePreserving e) : Stepwise fun z => f (e z) :=
  ⟨h.finite.subset (range_comp_subset_range e f), (m.ae h.ae).mono fun z a => (c.tendsto z).eventually a⟩

theorem mul_right (h : Stepwise f) (u : Z) : Stepwise fun z => f (z * u) :=
  h.precomp (by fun_prop) (measurePreserving_mul_right volume u).quasiMeasurePreserving

theorem mul_left (h : Stepwise f) (u : Z) : Stepwise fun z => f (u * z) :=
  h.precomp (by fun_prop) (measurePreserving_mul_left volume u).quasiMeasurePreserving

theorem inv (h : Stepwise f) : Stepwise fun z => f z⁻¹ := h.precomp (by fun_prop) (quasiMeasurePreserving_inv volume)

theorem mem {U : Set Z} (h : volume (frontier U) = 0) : Stepwise (· ∈ U) := ⟨toFinite _, (measure_eq_zero_iff_ae_notMem.1 h).mono fun z n => by
  rw [← mem_compl_iff, compl_frontier_eq_union_interior] at n
  obtain n | n := n <;> filter_upwards [mem_interior_iff_mem_nhds.1 n] with y m <;> have := interior_subset n <;> simp_all⟩

theorem _root_.FiniteCoverTheory.ae_pos_ne (Z : Flow) (a : ℝ) : ∀ᵐ z, Z.pos z ≠ a := Z.measurePreserving_pos.quasiMeasurePreserving.ae (p := (· ≠ a)) (Measure.ae_ne _ a)

theorem pos_lt (a : ℝ) : Stepwise fun z => Z.pos z < a := ⟨toFinite _, (ae_pos_ne Z a).mono fun z n => by
  obtain n | n := n.lt_or_gt
  · filter_upwards [(Z.continuous_pos.tendsto z).eventually_lt_const n] with y m; simp [m, n]
  · filter_upwards [(Z.continuous_pos.tendsto z).eventually_const_lt n] with y m; simp [m.not_gt, n.not_gt]⟩

theorem lt_pos (a : ℝ) : Stepwise fun z => a < Z.pos z := by simpa using (pos_lt (Z := Z) (-a)).inv

theorem pos_mem (a b : ℝ) : Stepwise fun z => Z.pos z ∈ Ioo a b := (lt_pos a).map₂ (pos_lt b) And

theorem ite {p : Z → Prop} [DecidablePred p] {f g : Z → ι} (hp : Stepwise p) (h : Stepwise f) (k : Stepwise g) :
    Stepwise fun z => if p z then f z else g z := by
  classical convert hp.map₂ (h.prod k) fun p x => if p then x.1 else x.2

theorem bind {F : ι → Z → κ} (h : Stepwise f) (k : ∀ i, Stepwise (F i)) : Stepwise fun z => F (f z) z := by
  refine ⟨(h.finite.biUnion fun i _ => (k i).finite).subset (by rintro _ ⟨z, rfl⟩; exact mem_biUnion ⟨z, rfl⟩ ⟨z, rfl⟩), ?_⟩
  filter_upwards [h.ae, (ae_ball_iff h.finite.countable).2 fun i _ => (k i).ae] with z a b
  filter_upwards [a, b _ ⟨z, rfl⟩] with y a b; rw [a, b]

theorem isPartition (h : Stepwise f) (ψ : Z → ℝ) : IsPartition ψ h.finite.toFinset (cellOf f) :=
  ⟨isOpen_cellOf f, fun _ _ _ _ n => disjoint_left.2 fun _ a b => n ((eq_of_mem_cellOf a).symm.trans (eq_of_mem_cellOf b)),
    h.ae.mono fun z a _ => ⟨f z, by simp, mem_interior_iff_mem_nhds.2 a⟩⟩

theorem exists_index [Finite ι] (o : ∀ i, IsOpen (U i)) (d : Pairwise fun i j => Disjoint (U i) (U j)) (a : ∀ᵐ z, ∃ i, z ∈ U i) :
    ∃ f : Z → ι, Stepwise f ∧ ∀ i, ∀ z ∈ U i, f z = i := by
  have : Nonempty ι := let ⟨_, i, _⟩ := a.exists; ⟨i⟩
  have e (i z) (m : z ∈ U i) : Classical.epsilon (z ∈ U ·) = i :=
    d.eq (not_disjoint_iff.2 ⟨z, Classical.epsilon_spec (p := (z ∈ U ·)) ⟨i, m⟩, m⟩)
  exact ⟨_, ⟨toFinite _, a.mono fun z ⟨i, m⟩ => ((o i).eventually_mem m).mono fun y k => (e i y k).trans (e i z m).symm⟩, e⟩

theorem aestronglyMeasurable {f : Z → ℝ} (h : Stepwise f) : AEStronglyMeasurable f := by
  have o : IsOpen {z | ∀ᶠ y in 𝓝 z, f y = f z} := isOpen_iff_eventually.2 fun z a => a.eventually_nhds.mono fun y b => b.mono fun x c => c.trans b.self_of_nhds.symm
  rw [← Measure.restrict_eq_self_of_ae_mem (μ := volume) (s := {z | ∀ᶠ y in 𝓝 z, f y = f z}) h.ae]
  exact ContinuousOn.aestronglyMeasurable (fun z a => (tendsto_const_nhds.congr' (EventuallyEq.symm a)).mono_left nhdsWithin_le_nhds) o.measurableSet

theorem integrable {f : Z → ℝ} (h : Stepwise f) (i : Integrable ψ) : Integrable fun z => ψ z * f z :=
  let ⟨_, c⟩ := h.finite.isBounded.exists_norm_le
  i.mul_bdd h.aestronglyMeasurable (.of_forall fun z => c _ ⟨z, rfl⟩)

end Stepwise

namespace IsPartition

theorem integral_eq (h : IsPartition ψ s U) (i : Integrable ψ) {F : Z → ℝ} {c : ι → ℝ} (e : ∀ i ∈ s, ∀ z ∈ U i, ψ z ≠ 0 → F z = c i) :
    ∫ z, ψ z * F z = ∑ i ∈ s, mass ((U i).indicator ψ) * c i := by
  simp only [mass, ← integral_mul_const]
  rw [← integral_finsetSum _ fun j _ => (i.indicator (h.isOpen j).measurableSet).mul_const _]
  refine integral_congr_ae (h.ae.mono fun z a => ?_)
  by_cases n : ψ z = 0
  · classical simp [indicator_apply, n]
  obtain ⟨j, m, u⟩ := a n
  dsimp only
  rw [Finset.sum_eq_single_of_mem j m fun k l d => by simp [disjoint_right.1 (h.disjoint l m d) u], indicator_of_mem u, e j m z u n]

theorem sum_mass (h : IsPartition ψ s U) (i : Integrable ψ) : ∑ i ∈ s, mass ((U i).indicator ψ) = mass ψ := by
  simpa [mass] using (h.integral_eq i (F := 1) (c := 1) (by simp)).symm

theorem mono {φ : Z → ℝ} (h : IsPartition ψ s U) (l : ∀ z, φ z ≠ 0 → ψ z ≠ 0) : IsPartition φ s U :=
  ⟨h.isOpen, h.disjoint, h.ae.mono fun z a n => a (l z n)⟩

theorem inter {t : Finset κ} {V : κ → Set Z} (h : IsPartition ψ s U) (k : IsPartition ψ t V) : IsPartition ψ (s ×ˢ t) fun i => U i.1 ∩ V i.2 := by
  refine ⟨fun _ => (h.isOpen _).inter (k.isOpen _), fun i a j b n => disjoint_left.2 fun z c d => n ?_, ?_⟩
  · simp only [Finset.coe_product, mem_prod] at a b
    exact Prod.ext (h.disjoint.elim_set a.1 b.1 z c.1 d.1) (k.disjoint.elim_set a.2 b.2 z c.2 d.2)
  · filter_upwards [h.ae, k.ae] with z a b n
    obtain ⟨i, m, a⟩ := a n; obtain ⟨j, l, b⟩ := b n
    exact ⟨(i, j), Finset.mk_mem_product m l, a, b⟩

end IsPartition

def meanOver (ψ F : Z → ℝ) : ℝ := (∫ z, ψ z * F z) / mass ψ

theorem meanOver_const (p : 0 < mass ψ) (c : ℝ) : meanOver ψ (fun _ => c) = c := by
  rw [meanOver, integral_mul_const]; exact mul_div_cancel_left₀ _ p.ne'

theorem meanOver_congr {F G : Z → ℝ} (e : ∀ z, ψ z ≠ 0 → F z = G z) : meanOver ψ F = meanOver ψ G := by
  unfold meanOver; congr 2 with z; by_cases n : ψ z = 0 <;> simp [n, e]

theorem meanOver_mono (o : IsOpenProfile ψ) {F G : Z → ℝ} (h : Stepwise F) (k : Stepwise G) (l : ∀ᵐ z, ψ z ≠ 0 → F z ≤ G z) :
    meanOver ψ F ≤ meanOver ψ G := by
  refine div_le_div_of_nonneg_right (integral_mono_ae (h.integrable o.profile.integrable) (k.integrable o.profile.integrable)
    (l.mono fun z l => ?_)) (mass_nonneg o.profile)
  by_cases n : ψ z = 0
  · simp [n]
  · exact mul_le_mul_of_nonneg_left (l n) (o.nonneg z)

theorem meanOver_le (o : IsOpenProfile ψ) (p : 0 < mass ψ) {F : Z → ℝ} {c : ℝ} (h : Stepwise F) (l : ∀ᵐ z, ψ z ≠ 0 → F z ≤ c) : meanOver ψ F ≤ c :=
  (meanOver_mono o h (.const c) l).trans_eq (meanOver_const p c)

theorem le_meanOver (o : IsOpenProfile ψ) (p : 0 < mass ψ) {F : Z → ℝ} {c : ℝ} (h : Stepwise F) (l : ∀ᵐ z, ψ z ≠ 0 → c ≤ F z) : c ≤ meanOver ψ F :=
  (meanOver_const p c).ge.trans (meanOver_mono o (.const c) h l)

theorem meanOver_add (o : IsOpenProfile ψ) {F G : Z → ℝ} (h : Stepwise F) (k : Stepwise G) :
    meanOver ψ (fun z => F z + G z) = meanOver ψ F + meanOver ψ G := by
  simp only [meanOver, mul_add]; rw [integral_add (h.integrable o.profile.integrable) (k.integrable o.profile.integrable), add_div]

theorem meanOver_sub (o : IsOpenProfile ψ) {F G : Z → ℝ} (h : Stepwise F) (k : Stepwise G) :
    meanOver ψ (fun z => F z - G z) = meanOver ψ F - meanOver ψ G := by
  simp only [meanOver, mul_sub]; rw [integral_sub (h.integrable o.profile.integrable) (k.integrable o.profile.integrable), sub_div]

theorem meanOver_mul (c : ℝ) (F : Z → ℝ) : meanOver ψ (fun z => c * F z) = c * meanOver ψ F := by
  simp only [meanOver, mul_left_comm _ c, integral_const_mul, mul_div_assoc]

theorem Stepwise.exists_mixture {Ω : Type*} [MeasurableSpace Ω] (h : Stepwise f) (o : IsOpenProfile ψ) (μ : ι → Measure Ω) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ ν : Measure Ω, IsFiniteMeasure ν ∧ (∀ S, ν.real S = meanOver ψ fun z => (μ (f z)).real S) ∧
      ∀ g : Ω → ℝ, (∀ i, Integrable g (μ i)) → Integrable g ν ∧ ∫ x, g x ∂ν = meanOver ψ fun z => ∫ x, g x ∂μ (f z) := by
  obtain ⟨c, k⟩ : ∃ c : ι → NNReal, ∀ i, c i = mass ((cellOf f i).indicator ψ) / mass ψ :=
    ⟨fun i => ⟨_, div_nonneg (integral_nonneg (indicator_nonneg (s := cellOf f i) fun z _ => o.nonneg z)) (mass_nonneg o.profile)⟩, fun _ => rfl⟩
  have e (F : ι → ℝ) : meanOver ψ (fun z => F (f z)) = ∑ i ∈ h.finite.toFinset, c i * F i := by
    rw [meanOver, (h.isPartition ψ).integral_eq o.profile.integrable (c := F) fun _ _ _ m _ => congrArg F (eq_of_mem_cellOf m), Finset.sum_div]
    simp only [k, mul_div_right_comm]
  refine ⟨∑ i ∈ h.finite.toFinset, c i • μ i, inferInstance, fun S => ?_, fun g k => ⟨integrable_finsetSum_measure.2 fun i _ => (k i).smul_measure_nnreal, ?_⟩⟩
  · rw [e fun i => (μ i).real S, Measure.real, Measure.finsetSum_apply, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    simp [Measure.real]
  · rw [e fun i => ∫ x, g x ∂μ i, integral_finsetSum_measure fun i _ => (k i).smul_measure_nnreal]; simp [NNReal.smul_def]

end FiniteCoverTheory
