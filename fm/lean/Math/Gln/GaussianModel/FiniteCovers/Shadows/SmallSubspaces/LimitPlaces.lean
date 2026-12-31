import Gln.GaussianModel.FiniteCovers.Shadows.Basic
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Places MeasureTheory Set Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ε η : ℝ}

variable (L) in
structure Index where
  t : ℝ
  i : ℕ
  v : L.Place

variable (L Z) in
structure Probes where
  𝒰 : Ultrafilter ℕ
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop
  P : ℕ → Probe L Z
  C : ℝ
  mass_le (i) : (P i).μ.real univ ≤ C

theorem exists_slowly {l : Filter ℕ} (le : l ≤ atTop) {p : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ i in l, p n i) :
    ∃ N : ℕ → ℕ, Tendsto N l atTop ∧ ∀ᶠ i in l, p (N i) i := by
  classical
  exact ⟨fun i => Nat.findGreatest (p · i) i, tendsto_atTop.2 fun n => by
    filter_upwards [h n, le (eventually_ge_atTop n)] with i a b using Nat.le_findGreatest b a,
    (h 0).mono fun i => Nat.findGreatest_spec (P := (p · i)) i.zero_le⟩

namespace Probes
variable (D : Probes L Z) {p q : Index L → Prop}

theorem real_le (i A) : (D.P i).μ.real A ≤ D.C := (measureReal_mono (subset_univ A)).trans (D.mass_le i)

theorem C_nonneg : 0 ≤ D.C := measureReal_nonneg.trans (D.mass_le 0)

def HoldsForFewIndices (ε : ℝ) (p : Index L → Prop) : Prop := ∀ᶠ t in 𝓝[>] 0, ∀ᶠ i in D.𝒰, (D.P i).μ.real {v | p ⟨t, i, v⟩} ≤ ε

variable {D} in
theorem HoldsForFewIndices.mono (h : D.HoldsForFewIndices ε p) (l : ε ≤ η) (k : ∀ ξ, q ξ → p ξ) : D.HoldsForFewIndices η q :=
  Eventually.mono h fun _ h => h.mono fun _ h => (measureReal_mono fun _ => k _).trans (h.trans l)

variable {D} in
theorem HoldsForFewIndices.or (h : D.HoldsForFewIndices ε p) (k : D.HoldsForFewIndices η q) : D.HoldsForFewIndices (ε + η) fun ξ => p ξ ∨ q ξ := by
  filter_upwards [h, k] with t h k; filter_upwards [h, k] with i h k
  exact (measureReal_union_le ..).trans (add_le_add h k)

def most : Filter (Index L) := .comk (fun A => ∀ ε > 0, D.HoldsForFewIndices ε (· ∈ A)) (fun _ e => by simp [HoldsForFewIndices, e.le])
  (fun _ h _ l ε e => (h ε e).mono le_rfl l) fun _ h _ k ε e => ((h _ (half_pos e)).or (k _ (half_pos e))).mono (by simp) fun _ => id

variable {D}

theorem most_iff : (∀ᶠ ξ in D.most, p ξ) ↔ ∀ ε > 0, D.HoldsForFewIndices ε fun ξ => ¬p ξ := .rfl

theorem HoldsForFewIndices.mono_most (h : D.HoldsForFewIndices ε p) (l : ε < η) (k : ∀ᶠ ξ in D.most, q ξ → p ξ) : D.HoldsForFewIndices η q :=
  (h.or (most_iff.1 k _ (sub_pos.2 l))).mono (by simp) (by grind)

theorem most_of (h : ∀ᶠ t in 𝓝[>] 0, ∀ᶠ i in D.𝒰, ∀ᵐ v ∂(D.P i).μ, p ⟨t, i, v⟩) : ∀ᶠ ξ in D.most, p ξ :=
  most_iff.2 fun _ e => h.mono fun _ h => h.mono fun _ h => by simpa [Measure.real, ae_iff.1 h] using e.le

variable (D) in
theorem most_good : ∀ᶠ ξ in D.most, (D.P ξ.i).Good ξ.v ∧ 0 < ξ.t :=
  most_of (eventually_mem_nhdsWithin.mono fun _ t => .of_forall fun i => (D.P i).ae_good.mono fun _ h => ⟨h, t⟩)

variable (D) in
theorem tendsto_t : Tendsto Index.t D.most (𝓝[>] 0) := fun _ h => most_of (Eventually.mono h fun _ h => .of_forall fun _ => .of_forall fun _ => h)

variable (D) in
theorem tendsto_i : Tendsto Index.i D.most D.𝒰 := fun _ h => most_of (.of_forall fun _ => Eventually.mono h fun _ h => .of_forall fun _ => h)

theorem few_of_integral_le (e : 0 < η) (h : ∀ᶠ t in 𝓝[>] 0, ∀ᶠ i in D.𝒰, ∃ f : L.Place → ℝ, Integrable f (D.P i).μ ∧ ∫ v, f v ∂(D.P i).μ ≤ η * ε ∧
    ∀ᵐ v ∂(D.P i).μ, 0 ≤ f v ∧ (p ⟨t, i, v⟩ → η ≤ f v)) : D.HoldsForFewIndices ε p :=
  h.mono fun _ h => h.mono fun _ ⟨_, i, l, k⟩ => (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (k.mono fun _ k => k.2))).trans <|
    le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (k.mono fun _ k => k.1) i η).trans l) e

variable (D) in
structure Pt where
  filter : Ultrafilter (Index L)
  le : ↑filter ≤ D.most

theorem most_of_pt (h : ∀ x : D.Pt, ∀ᶠ ξ in x.filter, p ξ) : ∀ᶠ ξ in D.most, p ξ := mem_iff_ultrafilter.2 fun u l => h ⟨u, l⟩

theorem exists_pt (h : ∃ᶠ ξ in D.most, p ξ) : ∃ x : D.Pt, ∀ᶠ ξ in x.filter, p ξ := by
  by_contra n; exact h (most_of_pt fun x => Ultrafilter.eventually_not.2 fun k => n ⟨x, k⟩)

theorem Pt.exists_avoid (x : D.Pt) (h : ∀ᶠ ξ in x.filter, p ξ) : ∃ ε > 0, ∀ q, D.HoldsForFewIndices ε q → ∃ y : D.Pt, ∀ᶠ ξ in y.filter, p ξ ∧ ¬q ξ := by
  obtain ⟨ε, e, n⟩ := not_forall₂.1 (mt most_iff.2 (h.frequently.filter_mono x.le))
  exact ⟨_, half_pos e, fun q k => exists_pt fun m => n (k.mono_most (half_lt_self e) (m.mono (by grind)))⟩

variable (D) in
def cell (U : ℕ → Set Z) : Set D.Pt := {x | ∀ᶠ ξ : Index L in x.filter, (D.P ξ.i).ζ ξ.v ∈ U ξ.i}

instance : TopologicalSpace D.Pt where
  IsOpen V := ∀ x ∈ V, ∃ U, (∀ i, MeasurableSet (U i)) ∧ x ∈ D.cell U ∧ D.cell U ⊆ V
  isOpen_univ _ _ := ⟨fun _ => univ, by simp [cell]⟩
  isOpen_inter _ _ h k x m :=
    let ⟨U, a, b, c⟩ := h x m.1; let ⟨V, a', b', c'⟩ := k x m.2
    ⟨fun i => U i ∩ V i, fun i => (a i).inter (a' i), Eventually.and b b', fun _ y => ⟨c (eventually_and.1 y).1, c' (eventually_and.1 y).2⟩⟩
  isOpen_sUnion _ h x := fun ⟨V, v, m⟩ => (h V v x m).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans (subset_sUnion_of_mem v)⟩

theorem isOpen_cell {U} (h : ∀ i, MeasurableSet (U i)) : IsOpen (D.cell U) := isOpen_mk.2 fun _ m => ⟨U, h, m, subset_rfl⟩

theorem Pt.exists_cell {x : D.Pt} {V} (h : V ∈ 𝓝 x) : ∃ U, (∀ i, MeasurableSet (U i)) ∧ x ∈ D.cell U ∧ D.cell U ⊆ V :=
  let ⟨_, l, o, m⟩ := mem_nhds_iff.1 h; (isOpen_mk.1 o x m).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans l⟩

theorem cell_nonempty {U} : (D.cell U).Nonempty ↔ ∃ ε > 0, ∀ᶠ i in D.𝒰, ε < (D.P i).μ.real ((D.P i).ζ ⁻¹' U i) := by
  refine Iff.trans ⟨fun ⟨x, h⟩ => (Eventually.frequently h).filter_mono x.le, exists_pt⟩ ?_
  rw [Filter.Frequently, most_iff]; simp [HoldsForFewIndices, preimage]

theorem continuous_of_near {f : Index L → ℝ} {F : D.Pt → ℝ} (lim : ∀ x, Tendsto f x.filter (𝓝 (F x)))
    (h : ∀ ε > 0, ∃ g : ℕ → L.Place → ℝ, (∀ i, (D.P i).Galois (g i)) ∧ D.HoldsForFewIndices ε fun ξ => ε < |f ξ - g ξ.i ξ.v|) : Continuous F := by
  obtain ⟨e, anti, pos, zero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g G near using fun n => h _ (pos n)
  have (m : ℕ) : ∀ᶠ i in D.𝒰, ∀ n ∈ Finset.Iic m, (D.P i).μ.real {v | 2 * e n < |g n i v - g m i v|} ≤ 2 * e n :=
    (eventually_all_finset _).2 fun n l => by
      have := anti.antitone (Finset.mem_Iic.1 l)
      have k : D.HoldsForFewIndices (2 * e n) fun ξ => 2 * e n < |g n ξ.i ξ.v - g m ξ.i ξ.v| := ((near n).or (near m)).mono (by linarith) (by grind)
      exact (Eventually.exists k).elim fun _ => id
  obtain ⟨N, big, k⟩ := exists_slowly D.le_atTop this
  have t : Tendsto (fun ξ => f ξ - g (N ξ.i) ξ.i ξ.v) D.most (𝓝 0) := Metric.tendsto_nhds.2 fun ε p => most_iff.2 fun η q => by
    obtain ⟨n, a, b⟩ := ((zero.eventually_lt_const (u := ε / 3) (by positivity)).and (zero.eventually_lt_const (u := η / 3) (by positivity))).exists
    have k : D.HoldsForFewIndices (2 * e n) fun ξ => 2 * e n < |g n ξ.i ξ.v - g (N ξ.i) ξ.i ξ.v| := .of_forall fun _ => by
      filter_upwards [k, big.eventually_ge_atTop n] with i k l using k n (Finset.mem_Iic.2 l)
    exact ((near n).or k).mono (by linarith) fun ξ => by rw [Real.dist_eq]; grind
  have t (x : D.Pt) : Tendsto (fun ξ : Index L => g (N ξ.i) ξ.i ξ.v) x.filter (𝓝 (F x)) := by simpa using (lim x).sub (t.mono_left x.le)
  refine continuous_iff_continuousAt.2 fun x => (closed_nhds_basis _).tendsto_right_iff.2 fun A a => ?_
  choose U u k using fun i => (G (N i) i).exists_set a.2.measurableSet
  have k (y : D.Pt) : y ∈ D.cell U ↔ ∀ᶠ ξ : Index L in y.filter, g (N ξ.i) ξ.i ξ.v ∈ A :=
    eventually_congr (y.le (most_of (.of_forall fun _ => .of_forall k)))
  filter_upwards [(isOpen_cell u).mem_nhds ((k x).2 (t x a.1))] with y m using a.2.mem_of_tendsto (t y) ((k y).1 m)

theorem integral_le_of_pt {U} (u : ∀ i, MeasurableSet (U i)) {f : Index L → ℝ} {B c : ℝ} (int : ∀ t > 0, ∀ i, Integrable (f ⟨t, i, ·⟩) (D.P i).μ)
    (b : ∀ ξ, 0 < ξ.t → f ξ ≤ B) (h : ∀ x ∈ D.cell U, ∃ a ≤ c, Tendsto f x.filter (𝓝 a)) (e : 0 < ε) :
    ∀ᶠ t in 𝓝[>] 0, ∀ᶠ i in D.𝒰, ∫ v in (D.P i).ζ ⁻¹' U i, f ⟨t, i, v⟩ ∂(D.P i).μ ≤ c * (D.P i).μ.real ((D.P i).ζ ⁻¹' U i) + ε := by
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt e (D.C + |B - c|)
  have k : ∀ᶠ ξ in D.most, (D.P ξ.i).ζ ξ.v ∈ U ξ.i → f ξ ≤ c + η := most_of_pt fun x => Ultrafilter.eventually_imp.2 fun m =>
    let ⟨a, l, t⟩ := h x m; t.eventually_le_const (by linarith)
  filter_upwards [most_iff.1 k η p, eventually_mem_nhdsWithin] with t k t0; filter_upwards [k] with i k
  set ν := (D.P i).μ.restrict ((D.P i).ζ ⁻¹' U i) with hν
  have int : Integrable _ ν := (int t t0 i).restrict
  have m : NullMeasurableSet {v | c + η < f ⟨t, i, v⟩} ν := nullMeasurableSet_lt aemeasurable_const int.aemeasurable
  have j := (integrable_const (μ := ν) |B - c|).indicator₀ m
  have h := integral_mono int ((integrable_const (c + η)).add j) fun v => by
    have := b ⟨t, i, v⟩ t0; simp only [Pi.add_apply, indicator_apply, mem_ofPred_eq]; grind
  have k : ν.real {v | c + η < f ⟨t, i, v⟩} ≤ η := by
    rw [measureReal_restrict_apply' ((D.P i).measurable (u i))]; exact (measureReal_mono fun v h => by grind).trans k
  rw [integral_add' (integrable_const _) j, integral_indicator₀ m, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at h
  nlinarith [D.real_le i ((D.P i).ζ ⁻¹' U i), abs_nonneg (B - c)]

end Probes
end FiniteCoverTheory.Shadows
