import Gln.GaussianModel.AllRanks.ModeratePlaces.MeasurableLaws

noncomputable section

namespace Grand.Place

open GaussianFoundations.Laurent QuaternionForms Set Filter Topology MeasureTheory
open scoped ENNReal

section

variable {E : Type} [VField E] {a b c : E} {n s : ℝ}

def poleTo (n : ℝ) (a : E) : ℝ := ∫ s in Ioc 0 n, rks (-s) a

theorem rks_add_int (h : 0 ≤ v b) (l : s < 0) : rks s (a + b) = rks s a := rks_add_of_rks_eq_zero (rks_eq_zero_of_le (r := 0) h l) a

theorem poleTo_add_int (h : 0 ≤ v b) : poleTo n (a + b) = poleTo n a :=
  setIntegral_congr_fun measurableSet_Ioc fun _ m => rks_add_int h (neg_lt_zero.2 m.1)

theorem abs_poleTo_sub_le (p : 0 ≤ n) (a b : E) : |poleTo n a - lenTo n b| ≤ ‖a * b - 1‖ * n := by
  have m : Antitone fun s => rks (-s) a := fun _ _ l => rks_mono a (neg_le_neg l)
  have m' : Antitone fun s => 1 - rks s b := fun _ _ l => sub_le_sub_left (rks_mono b l) 1
  have k (s) := abs_le.1 ((abs_rks_sub_le s (a * b) 1).trans (rks_le_rank ..))
  rw [poleTo, lenTo, ← integral_sub m.intervalIntegrable.1 m'.intervalIntegrable.1, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const_ae' (C := ‖a * b - 1‖) (by simp) ?_).trans (by simp [p])
  filter_upwards [m.countable_not_continuousAt.ae_notMem volume] with s c _
  refine abs_le.2 ⟨?_, le_of_tendsto (x := 𝓝[>] s) (((not_not.1 c).tendsto.mono_left nhdsWithin_le_nhds).sub_const _) ?_⟩
  · have := rks_mul_le (-s) s a b
    have := (k (-s + s)).1
    rw [rks_one, ite_eq_left (by simp)] at this; linarith
  filter_upwards [self_mem_nhdsWithin] with t (l : s < t)
  have := rks_sylvester (-t) s a b
  have := (k (-t + s)).2
  rw [rks_one, ite_eq_right (by linarith)] at this; linarith

theorem poleTo_eq (p : 0 ≤ n) (e : a * b = 1) : poleTo n a = lenTo n b := by simpa [e, sub_eq_zero] using abs_poleTo_sub_le p a b

theorem poleTo_spec (p : 0 ≤ n) (a : E) :
    0 ≤ poleTo n a ∧ poleTo n a ≤ n ∧ .ofReal (poleTo n a) ≤ pole a ∧ ((-n : ℝ) ≤ v a → pole a = .ofReal (poleTo n a)) := by
  obtain ⟨b, d, h, -, e⟩ := Valued.LengthLaw.exists_inverse_int a
  rw [← poleTo_add_int h, ← Valued.LengthLaw.pole_add_int h, poleTo_eq p e, ← len_eq_pole (mul_eq_one_symm e)]
  refine ⟨by simp, lenTo_le p d, lenTo_le_len .., fun k => len_eq_lenTo (rks_eq_one_iff.2 ⟨.of_mul_eq_one_right _ e, ?_⟩)⟩
  rw [Valued.Basic.inverse_eq (mul_eq_one_symm e)]
  exact le_v_add k (le_v_of_le (s := 0) h (by simpa))

theorem rks_lt_iff (e : a * b = 1) {r : ℝ} : rks s a < r ↔ ∃ q : ℚ, s + q < 0 ∧ 1 - r < rks q b := by
  refine ⟨fun l => ?_, fun ⟨q, l, _⟩ => by linarith [rks_add_rks_inverse_le e l]⟩
  obtain ⟨t, l, k⟩ := (((tendsto_rks_right s a).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually_lt_const l).and self_mem_nhdsWithin |>.exists
  obtain ⟨q, k, m⟩ := exists_rat_btwn (neg_lt_neg (show s < t from k))
  exact ⟨q, by linarith, by linarith [le_rks_add_rks_inverse (s := t) (r := q) e (by linarith)]⟩

theorem rks_mul_resolvent (e : (a - c) * b = 1) (h : 0 ≤ v b) (k : 0 ≤ v c) (p : 0 ≤ s) : rks s (a * b) = rks s a := by
  refine (rks_mul_int_le h s a).antisymm (Valued.Basic.le_rks fun d l => ?_)
  rw [← sub_zero s, ← (within_one_sub ((EReal.coe_nonneg.2 p).trans_lt l)).rks_mul_left]
  refine (rks_le (b := d * -c) (l.trans_le (v_le_mul_right (by simpa) d)) _).trans (le_of_eq_of_le (congrArg _ ?_) (rank_mul_le_left _ (a - c)))
  linear_combination (norm := noncomm_ring) -a * mul_eq_one_symm e

end

variable {X : Type*} [MeasurableSpace X] {E : X → Type} [∀ x, VField (E x)] {a : ∀ x, E x} {n : ℝ}

theorem LawMeasurable.integrable_poleTo (h : LawMeasurable a) (p : 0 ≤ n) (μ : Measure X) [IsFiniteMeasure μ] : Integrable (fun x => poleTo n (a x)) μ :=
  .of_bound (h.uncurry.comp (measurable_id.prodMap measurable_neg)).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable n <|
    .of_forall fun _ => (abs_of_nonneg (poleTo_spec p _).1).trans_le (poleTo_spec p _).2.1

end Grand.Place
