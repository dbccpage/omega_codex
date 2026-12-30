import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace FiniteCoverTheory.Converse.Boxes
open Filter Topology MeasureTheory Set Real

variable {I J α : Type*} [MeasurableSpace α] {l : Filter I} {μ : I → Measure α} {f g : I → ℝ} {B c : ℝ}

def Small (l : Filter I) (f : I → ℝ) : Prop := ∀ ε > 0, ∀ᶠ i in l, f i ≤ ε

theorem _root_.Filter.Tendsto.toSmall (h : Tendsto f l (𝓝 0)) : Small l f := fun _ p => h.eventually (ge_mem_nhds p)

namespace Small

theorem zero : Small l fun _ => 0 := tendsto_const_nhds.toSmall

theorem of_le (h : Small l g) (k : ∀ᶠ i in l, f i ≤ g i) : Small l f := fun ε p => (k.and (h ε p)).mono fun _ a => a.1.trans a.2

theorem mono (h : Small l g) (k : ∀ i, f i ≤ g i) : Small l f := h.of_le (.of_forall k)

theorem comp {l' : Filter J} {u : J → I} (h : Small l f) (t : Tendsto u l' l) : Small l' fun j => f (u j) := fun ε p => t.eventually (h ε p)

theorem add (h : Small l f) (k : Small l g) : Small l fun i => f i + g i := fun ε p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with i a b; linarith

theorem sum {s : Finset J} {f : J → I → ℝ} (h : ∀ j ∈ s, Small l (f j)) : Small l fun i => ∑ j ∈ s, f j i := by
  induction s using Finset.cons_induction with
  | empty => simpa using zero
  | cons a s _ k => simpa only [Finset.sum_cons] using (h a (by simp)).add (k fun j m => h j (by simp [m]))

theorem of_forall {e : ℝ → ℝ} (h : ∀ ε ∈ Ioc 0 1, ∀ᶠ i in l, f i ≤ e ε) (c : Continuous e := by fun_prop) (z : e 0 = 0 := by simp) : Small l f := by
  intro ε p
  obtain ⟨δ, a, b⟩ := ((((c.tendsto' 0 0 z).eventually (ge_mem_nhds p)).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT one_pos)).exists
  exact (h δ b).mono fun _ l => l.trans a

theorem mul (h : Small l f) (k : ∀ᶠ i in l, g i ∈ Icc 0 B) : Small l fun i => f i * g i := of_forall (e := (· * B)) fun ε p => by
  filter_upwards [h ε p.1, k] with i a b using mul_le_mul a b.2 b.1 p.1.le

theorem const_mul (h : Small l f) (c : ℝ) (p : 0 ≤ c := by positivity) : Small l fun i => c * f i :=
  (h.mul (g := fun _ => c) (.of_forall fun _ => ⟨p, le_rfl⟩)).mono fun _ => (mul_comm ..).le

theorem sqrt (h : Small l f) : Small l fun i => √(f i) := of_forall (e := Real.sqrt) fun ε p => (h ε p.1).mono fun _ => sqrt_le_sqrt

theorem of_sq (h : Small l fun i => f i ^ 2) : Small l f := h.sqrt.mono fun _ => le_sqrt_of_sq_le le_rfl

theorem tendsto (h : Small l f) (n : ∀ᶠ i in l, 0 ≤ f i) : Tendsto f l (𝓝 0) :=
  tendsto_order.2 ⟨fun _ a => n.mono fun _ => a.trans_le, fun _ p => (h _ (half_pos p)).mono fun _ a => a.trans_lt (half_lt_self p)⟩

end Small

def mostly (l : Filter I) (μ : I → Measure α) : Filter (I × α) :=
  .comk (fun s => Tendsto (fun i => μ i {a | (i, a) ∈ s}) l (𝓝 0)) (by simpa using tendsto_const_nhds)
    (fun _ h _ k => tendsto_nhds_bot_mono' h fun _ => measure_mono fun _ m => k m)
    fun _ h _ k => tendsto_nhds_bot_mono' ((h.add k).mono_right (by simp)) fun _ => measure_union_le ..

variable {p : I × α → Prop} {F : I × α → ℝ}

theorem eventually_mostly : (∀ᶠ x in mostly l μ, p x) ↔ Tendsto (fun i => μ i {a | ¬p (i, a)}) l (𝓝 0) := .rfl

theorem mostly_of_ae (h : ∀ᶠ i in l, ∀ᵐ a ∂μ i, p (i, a)) : ∀ᶠ x in mostly l μ, p x :=
  eventually_mostly.2 (tendsto_const_nhds.congr' (h.mono fun _ h => (ae_iff.1 h).symm))

theorem tendsto_mostly : Tendsto Prod.fst (mostly l μ) l := tendsto_iff_eventually.2 fun _ h => mostly_of_ae (h.mono fun _ h => .of_forall fun _ => h)

theorem exists_of_mostly {U : I → Set α} (h : ∀ᶠ x in mostly l μ, p x) (q : 0 < c) (k : ∀ᶠ i in l, c ≤ (μ i).real (U i)) :
    ∀ᶠ i in l, ∃ a ∈ U i, p (i, a) := by
  filter_upwards [(eventually_mostly.1 h).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 q)), k] with i a b
  by_contra! n
  exact a.not_ge ((ENNReal.ofReal_le_of_le_toReal b).trans (measure_mono n))

theorem Small.mostly_of_le [∀ i, IsFiniteMeasure (μ i)] (h : Small l f)
    (k : ∀ᶠ i in l, ∃ δ : α → ℝ, Integrable δ (μ i) ∧ (∀ᵐ a ∂μ i, 0 ≤ δ a ∧ F (i, a) ≤ δ a) ∧ ∫ a, δ a ∂μ i ≤ f i) : Small (mostly l μ) F := by
  refine fun ε p => eventually_mostly.2 ((ENNReal.tendsto_toReal_zero_iff).1 (((h.const_mul ε⁻¹).of_le ?_).tendsto (by simp)))
  filter_upwards [k] with i ⟨δ, a, b, c⟩
  refine (le_inv_mul_iff₀ p).2 (le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (b.mono fun _ => And.left) a ε).trans c))
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (by simp) (measure_mono_ae (b.mono fun _ l n => (le_of_not_ge n).trans l.2))) p.le

theorem Small.toMostly [∀ i, IsFiniteMeasure (μ i)] (h : Small l fun i => ∫ a, F (i, a) ∂μ i) (n : ∀ x, 0 ≤ F x)
    (k : ∀ᶠ i in l, Integrable (fun a => F (i, a)) (μ i)) : Small (mostly l μ) F :=
  h.mostly_of_le (k.mono fun _ k => ⟨_, k, .of_forall fun _ => ⟨n _, le_rfl⟩, le_rfl⟩)

theorem Small.integral [∀ i, IsProbabilityMeasure (μ i)] (h : Small (mostly l μ) F) (b : ∀ᶠ i in l, ∀ a, F (i, a) ≤ B) :
    Small l fun i => ∫ a, F (i, a) ∂μ i := .of_forall (e := fun ε => ε + ε * |B|) fun ε p => by
  filter_upwards [((ENNReal.tendsto_toReal_zero_iff).2 (eventually_mostly.1 (h ε p.1))).toSmall ε p.1, b] with i m b
  by_cases k : Integrable (fun a => F (i, a)) (μ i)
  · set U := toMeasurable (μ i) {a | ¬F (i, a) ≤ ε}
    have u : MeasurableSet U := measurableSet_toMeasurable ..
    have j := (integrable_const (μ := μ i) |B|).indicator u
    refine (integral_mono k ((integrable_const ε).add j) fun a => ?_).trans ?_
    · by_cases m : a ∈ U
      · simp only [Pi.add_apply, indicator_of_mem m]; linarith [b a, le_abs_self B, p.1]
      · simpa [m] using not_not.1 fun n => m (subset_toMeasurable _ _ n)
    · rw [integral_add' (integrable_const ε) j, integral_indicator_const _ u, measureReal_def, measure_toMeasurable]
      simpa using mul_le_mul_of_nonneg_right m (abs_nonneg B)
  · rw [integral_undef k]; have := p.1; positivity

theorem tendsto_root : Tendsto (fun n : ℕ => √n) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_margin (k : ℕ) (p : 0 < c) : Tendsto (fun n : ℕ => (n : ℝ) ^ k * exp (-c * √n)) atTop (𝓝 0) :=
  ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * k : ℕ) c p).comp tendsto_root).congr fun n => by
    rw [Function.comp, rpow_natCast, pow_mul, sq_sqrt n.cast_nonneg]

theorem eventually_far : ∀ᶠ n : ℕ in atTop, log (n ^ 3 : ℕ) ^ 2 ≤ √n / 2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 2 one_half_pos).bound (c := 1 / 18) (by norm_num))] with n h
  rw [← sqrt_eq_rpow, rpow_two, norm_of_nonneg (sq_nonneg _), norm_of_nonneg (sqrt_nonneg _)] at h
  rw [Nat.cast_pow, log_pow]; push_cast; linarith

theorem tendsto_cube : Tendsto (fun n : ℕ => n ^ 3) atTop atTop := tendsto_pow_atTop three_ne_zero

end FiniteCoverTheory.Converse.Boxes
