import Gln.GaussianModel.FiniteCovers.Shadows.StageProbes.RandomPoint
import Gln.GaussianModel.FiniteCovers.Shadows.Basic
import Gln.GaussianModel.Foundations.CodesAndCurves.PurePlaces
import Gln.GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Places MeasureTheory Set Filter Topology
open scoped symmDiff
variable {L L' : Lin} [World L] [World L'] {Z : Flow} {B : ℝ}

namespace Probe.Galois
variable [Sheaves L] [Places L] {P : Probe L Z} {f : L.Place → ℝ}

theorem of_limit {F : ℕ → L.Place → ℝ} (h : ∀ n, P.Galois (F n)) (t : ∀ᵐ v ∂P.μ, Tendsto (F · v) atTop (𝓝 (f v))) : P.Galois f := by
  choose g m e using h
  refine ⟨fun z => liminf (g · z) atTop, .liminf m, ?_⟩
  filter_upwards [t, ae_all_iff.2 e] with v t e
  simp only [← e, t.liminf_eq]

theorem of_errors (w : L.Place → ℝ) (h : ∀ ε > 0, ∃ g, P.Galois g ∧ ∃ G, Integrable G ∧ 0 ≤ G ∧ ∫ v, G v ≤ ε ∧ ∀ᵐ v ∂P.μ, |g v - f v| ≤ G v / w v) :
    P.Galois f := by
  choose g k G i p l e using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  obtain ⟨φ, -, t⟩ := GaussianFoundations.Probe.ae_tendsto_zero p i (squeeze_zero (fun n => integral_nonneg (p n)) l tendsto_one_div_add_atTop_nhds_zero_nat)
  refine of_limit (fun n => k (φ n)) ?_
  filter_upwards [P.ae_of t, ae_all_iff.2 e] with v t e
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => e (φ n)) (by simpa using t.div_const _))

end Probe.Galois

namespace Low

abbrev area (Z : Flow) (B : ℝ) : Measure Z := volume.restrict (Z.pos ⁻¹' Ioo (-B) B)

theorem measurableSet_region (Z : Flow) (B : ℝ) : MeasurableSet (Z.pos ⁻¹' Ioo (-B) B) := Z.measurable_pos measurableSet_Ioo

instance : IsFiniteMeasure (area Z B) := isFiniteMeasure_restrict.2 (by simp [Z.volume_preimage_pos])

theorem null_frontier (Z : Flow) {I : Set ℝ} (h : Convex ℝ I) : volume (frontier (Z.pos ⁻¹' I)) = 0 :=
  measure_mono_null (Z.continuous_pos.frontier_preimage_subset _) ((Z.volume_preimage_pos measurableSet_frontier).trans (h.addHaar_frontier _))

def gap (V V' : L.Div) : ℝ := ddeg V + ddeg V' - 2 * ddeg (V ⊓ V')

variable (L Z B) in
structure Parts where
  part : Set Z → L.Div
  nonneg (U) : 0 ≤ part U
  divDeg_inf {U U'} : MeasurableSet U → MeasurableSet U' → ddeg (part U ⊓ part U') = ddeg (part (U ∩ U'))
  divDeg_compl {U} : MeasurableSet U → ddeg (part U) + ddeg (part Uᶜ) = ddeg (part univ)
  degree_eq₂ {U} : MeasurableSet U → area Z B (frontier U) = 0 → ddeg (part U) = (area Z B).real U
  complete {U : ℕ → Set Z} : (∀ k, MeasurableSet (U k)) → ∃ V, 0 ≤ V ∧ ∀ k c, (∀ l ≥ k, gap (part (U l)) (part (U k)) ≤ c) → gap V (part (U k)) ≤ c

@[simps] def Parts.map (Q : Parts L Z B) (e : Ext L L') : Parts L' Z B where
  part U := e.div (Q.part U)
  nonneg U := e.div_nonneg (Q.nonneg U)
  divDeg_inf m m' := by simpa only [← e.div_inf, e.divisorDegree_div] using Q.divDeg_inf m m'
  divDeg_compl m := by simpa only [e.divisorDegree_div] using Q.divDeg_compl m
  degree_eq₂ m n := by simpa only [e.divisorDegree_div] using Q.degree_eq₂ m n
  complete m := let ⟨V, p, h⟩ := Q.complete m; ⟨e.div V, e.div_nonneg p, by simpa only [gap, ← e.div_inf, e.divisorDegree_div] using h⟩

variable [Sheaves L] [Places L] {V V' : L.Div} {U U' : Set Z}

theorem divDeg_inf_eq (p : 0 ≤ V) (p' : 0 ≤ V') : ddeg (V ⊓ V') = ∫ v, min (order V v) (order V' v) :=
  (integral_order (le_inf p p')).symm.trans (integral_congr_ae (order_inf p p'))

theorem integrable_min (V V' : L.Div) : Integrable fun v => min (order V v) (order V' v) := (integrable_order V).inf (integrable_order V')

theorem gap_eq (p : 0 ≤ V) (p' : 0 ≤ V') : gap V V' = ∫ v, |order V v - order V' v| := by
  have a := integrable_order V; have b := integrable_order V'
  rw [gap, divDeg_inf_eq p p', ← integral_order p, ← integral_order p', ← integral_add a b, ← integral_const_mul,
    ← integral_sub (by fun_prop) ((integrable_min V V').const_mul 2)]
  congr; ext; grind

namespace Parts
variable (Q : Parts L Z B)

abbrev J : L.Div := Q.part univ

theorem order_le (m : MeasurableSet U) (m' : MeasurableSet U') (l : U ⊆ U') : ∀ᵐ v, order (Q.part U) v ≤ order (Q.part U') v := by
  refine ((integral_eq_iff_of_ae_le (integrable_min (Q.part U) (Q.part U')) (integrable_order _) (.of_forall fun _ => min_le_left ..)).1 ?_).mono
    fun _ => min_eq_left_iff.1
  rw [← divDeg_inf_eq (Q.nonneg _) (Q.nonneg _), Q.divDeg_inf m m', inter_eq_left.2 l, integral_order (Q.nonneg _)]

theorem order_inter (m : MeasurableSet U) (m' : MeasurableSet U') :
    ∀ᵐ v, order (Q.part (U ∩ U')) v = min (order (Q.part U) v) (order (Q.part U') v) := by
  refine (integral_eq_iff_of_ae_le (integrable_order _) (integrable_min _ _) ?_).1 ?_
  · filter_upwards [Q.order_le (m.inter m') m inter_subset_left, Q.order_le (m.inter m') m' inter_subset_right] with v using le_min
  · rw [← divDeg_inf_eq (Q.nonneg _) (Q.nonneg _), Q.divDeg_inf m m', integral_order (Q.nonneg _)]

theorem order_compl (m : MeasurableSet U) :
    ∀ᵐ v, min (order (Q.part U) v) (order (Q.part Uᶜ) v) = 0 ∧ order (Q.part U) v + order (Q.part Uᶜ) v = order Q.J v := by
  have z : ∀ᵐ v, min (order (Q.part U) v) (order (Q.part Uᶜ) v) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => le_min (order_nonneg ..) (order_nonneg ..)) (integrable_min _ _)).1 <| by
      rw [← divDeg_inf_eq (Q.nonneg _) (Q.nonneg _), Q.divDeg_inf m m.compl]; simp [Q.degree_eq₂]
  refine z.and ((integral_eq_iff_of_ae_le ((integrable_order _).add (integrable_order _)) (integrable_order _) ?_).1 ?_)
  · filter_upwards [z, Q.order_le m .univ (subset_univ _), Q.order_le m.compl .univ (subset_univ _)] with v
    rw [Pi.add_apply]; grind
  · rw [integral_add' (integrable_order _) (integrable_order _)]; simp only [integral_order (Q.nonneg _), Q.divDeg_compl m]

def event (U : Set Z) : Set L.Place := {v | order (Q.part U) v ≠ 0}

theorem events : Events (weight Q.J) Q.event where
  measurable U := (measurable_order _ (measurableSet_singleton 0)).compl
  inter {U U'} m m' := ae_weight.2 <| (Q.order_inter m m').mono fun v => by
    have := order_nonneg (Q.part U) v; have := order_nonneg (Q.part U') v
    simp only [event, mem_ofPred_eq]; grind
  compl m := ae_weight.2 <| (Q.order_compl m).mono fun v => by simp only [event, mem_ofPred_eq]; grind

theorem order_event (m : MeasurableSet U) : order (Q.part U) =ᵐ[volume] (Q.event U).indicator (order Q.J) :=
  (Q.order_compl m).mono fun v => by simp only [event, indicator, mem_ofPred_eq]; grind

theorem _root_.FiniteCoverTheory.Shadows.Low.integral_indicator_order {A : Set L.Place} (m : MeasurableSet A) (V : L.Div) :
    ∫ v, A.indicator (order V) v = (weight V).real A := by
  rw [← integral_indicator_one m, integral_weight]; congr; ext v; by_cases h : v ∈ A <;> simp [h]

theorem weight_event (m : MeasurableSet U) (n : area Z B (frontier U) = 0) : weight Q.J (Q.event U) = area Z B U := by
  rw [← measureReal_eq_measureReal_iff, ← Q.degree_eq₂ m n, ← integral_order (Q.nonneg _), integral_congr_ae (Q.order_event m),
    integral_indicator_order (Q.events.measurable U)]

theorem exists_locates : ∃ ζ, Locates (weight Q.J) Q.event ζ := by
  have k := Z.isCompact_preimage_pos (isCompact_Icc (a := -B) (b := B))
  have m := k.measurableSet
  have z : weight Q.J (Q.event (Z.pos ⁻¹' Icc (-B) B)ᶜ) = 0 :=
    (Q.weight_event m.compl (Measure.absolutelyContinuous_restrict (by rw [frontier_compl]; exact null_frontier Z (convex_Icc ..)))).trans
      ((ae_restrict_mem (measurableSet_region Z B)).mono fun _ h => Ioo_subset_Icc_self h)
  refine Q.events.exists_locates k ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z, Q.events.compl m] with v; tauto

def ζ : L.Place → Z := Q.exists_locates.choose

theorem locates : Locates (weight Q.J) Q.event Q.ζ := Q.exists_locates.choose_spec

@[fun_prop] theorem measurable_ζ : Measurable Q.ζ := Q.locates.measurable

theorem preserving : MeasurePreserving Q.ζ (weight Q.J) (area Z B) := ⟨Q.measurable_ζ, Q.locates.law Q.events Q.weight_event⟩

theorem order_part (m : MeasurableSet U) (n : area Z B (frontier U) = 0) : order (Q.part U) =ᵐ[volume] (Q.ζ ⁻¹' U).indicator (order Q.J) := by
  filter_upwards [Q.order_event m, ae_weight.1 (Q.locates.mem_iff Q.events Q.weight_event m n)] with v
  have := order_nonneg Q.J v
  simp only [indicator, mem_preimage]; grind

theorem order_open (o : IsOpen U) : ∀ᵐ v ∂weight Q.J, Q.ζ v ∈ U → order (Q.part U) v = order Q.J v := by
  filter_upwards [Q.locates.mem o.measurableSet.compl, ae_weight.2 ((Q.order_compl o.measurableSet).mono fun _ h _ => h)] with v
  simp only [o.isClosed_compl.closure_eq, event, mem_ofPred_eq]; grind

theorem exists_part (m : MeasurableSet U) : ∃ V : L.Div, 0 ≤ V ∧ order V =ᵐ[volume] (Q.ζ ⁻¹' U).indicator (order Q.J) := by
  let o U := (Q.ζ ⁻¹' U).indicator (order Q.J)
  have i {U} (m : MeasurableSet U) : Integrable (o U) := (integrable_order _).indicator (Q.measurable_ζ m)
  have d {U U'} (m : MeasurableSet U) (m' : MeasurableSet U') : ∫ v, |o U v - o U' v| = (area Z B).real (U ∆ U') := by
    rw [← Q.preserving.measureReal_preimage (m.symmDiff m').nullMeasurableSet, ← integral_indicator_order (Q.measurable_ζ (m.symmDiff m'))]
    congr; ext v
    rw [← abs_indicator_symmDiff, abs_of_nonneg (indicator_nonneg (fun _ _ => order_nonneg ..) _)]; rfl
  choose W w n small using fun k : ℕ => exists_regular (area Z B) m (ε := 1 / (k + 1)) (by positivity)
  obtain ⟨V, p, near⟩ := Q.complete w
  have j := integrable_order V
  suffices ∫ v, |order V v - o U v| ≤ 0 from ⟨V, p, ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (j.sub (i m)).abs).1
    (this.antisymm (by positivity))).mono fun _ h => sub_eq_zero.1 (abs_eq_zero.1 h)⟩
  refine (ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3) fun k => ?_).trans (mul_zero (3 : ℝ)).le
  have e k := Q.order_part (w k) (n k)
  have a := near k (2 * (1 / (k + 1))) fun l h => by
    rw [gap_eq (Q.nonneg _) (Q.nonneg _), integral_congr_ae ((e l).comp₂ (|· - ·|) (e k)), d (w l) (w k)]
    grw [measureReal_symmDiff_le (t := U) _, symmDiff_comm, small, small, h]; linarith
  rw [gap_eq p (Q.nonneg _), integral_congr_ae (EventuallyEq.rfl.comp₂ (|· - ·|) (e k))] at a
  have b := d (w k) m
  rw [symmDiff_comm] at b
  have x : Integrable fun v => |order V v - o (W k) v| := (j.sub (i (w k))).abs
  have y : Integrable fun v => |o (W k) v - o U v| := ((i (w k)).sub (i m)).abs
  calc _ ≤ ∫ v, (|order V v - o (W k) v| + |o (W k) v - o U v|) := integral_mono (j.sub (i m)).abs (x.add y) fun _ => abs_sub_le ..
    _ ≤ _ := by rw [integral_add x y]; linarith [small k]

@[simps] def probe : Probe L Z := ⟨Q.J, Q.nonneg _, Q.ζ, Q.measurable_ζ, Q.exists_part, fun {ε} p => by
  let f (z : Z) := Fin.ofNat (⌊(B + B) / ε⌋₊ + 1) ⌊(Z.pos z + B) / ε⌋₊
  have m : Measurable f := (measurable_from_nat (f := Fin.ofNat _)).comp ((Z.measurable_pos.add_const B).div_const ε).nat_floor
  refine ⟨_, f, m, fun k => (Q.preserving.measureReal_preimage (m (measurableSet_singleton k)).nullMeasurableSet).trans_le
    (ENNReal.toReal_le_of_le_ofReal p.le ?_)⟩
  rw [Measure.restrict_apply' (measurableSet_region Z B)]
  refine (measure_mono ?_).trans ((Z.volume_pos_mem_Icc (k * ε - B) (k * ε - B + ε)).trans_le (by simp))
  rintro z ⟨rfl, a, b⟩
  have e : ⌊(Z.pos z + B) / ε⌋₊ = f z := (Nat.mod_eq_of_lt (Nat.lt_succ_of_le (by gcongr))).symm
  rw [Nat.floor_eq_iff (div_nonneg (by linarith) p.le), le_div_iff₀ p, div_lt_iff₀ p] at e
  constructor <;> linarith⟩

end Parts
end Low
end FiniteCoverTheory.Shadows
