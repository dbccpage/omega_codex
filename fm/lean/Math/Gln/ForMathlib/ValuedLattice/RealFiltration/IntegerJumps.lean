import Gln.ForMathlib.CatZeroCone.FiniteSum
import Gln.ForMathlib.ValuedLattice.RealFiltration.Inner

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

theorem Finset.sum_range_two_mul_sub_sub_one (c : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (2 * (c - j) - 1) = c ^ 2 - (c - n) ^ 2 := by
  induction n <;> grind [sum_range_succ, sum_range_zero]

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {R S : ℕ}

structure HasIntegerJumps (x : RealFiltration L) (R : ℕ) : Prop where
  step_ceil : ∀ a : ℝ, x.step ⌈a⌉ = x.step a
  isBounded : x.IsBounded R

theorem hasIntegerJumps_ofInt {s : ℤ → L} (anti : Antitone s) (top : s (-R) = ⊤)
    (bot : s (R + 1) = ⊥) : (ofInt anti top bot).HasIntegerJumps R where
  step_ceil a := by simp [ofInt]
  isBounded :=
    ⟨const_le_iff.2 fun a ha => eq_top_mono (anti (Int.ceil_le.2 (by simpa using ha))) top,
      le_const_iff.2 fun a ha => eq_bot_mono (anti (Int.lt_ceil.2 (by simpa using ha))) bot⟩

namespace IsBounded

variable (h : x.IsBounded R) {b : ℤ → ℝ} (hb : ∀ k : ℤ, b k ∈ Ioc (k - 1 : ℝ) k)

noncomputable def roundAt : RealFiltration L :=
  ofInt (s := fun k => x.step (b k)) (m := -R) (n := R + 1)
    (antitone_int_of_succ_le fun k => x.antitone_step (by grind [hb k, hb (k + 1)]))
    (h.top _ (by simpa using (hb (-R)).2)) (h.bot _ (by simpa using (hb (R + 1)).1))

theorem step_roundAt (a : ℝ) : (h.roundAt hb).step a = x.step (b ⌈a⌉) := rfl

noncomputable abbrev roundDown : RealFiltration L := h.roundAt (b := (↑)) (by simp)

theorem hasIntegerJumps_roundAt : (h.roundAt hb).HasIntegerJumps R := hasIntegerJumps_ofInt ..

theorem dist_roundAt_le : dist x (h.roundAt hb) ≤ √(mass L) := by
  have near : IsInterleaved (h.roundAt hb) x 1 :=
    ⟨fun a => x.antitone_step (by linarith [(hb ⌈a⌉).2, Int.ceil_lt_add_one a]),
      fun a => x.antitone_step (by linarith [(hb ⌈a⌉).1, Int.le_ceil a])⟩
  simpa using near.symm.dist_le

end IsBounded

theorem IsFinite.exists_hasIntegerJumps_lovasz_le (fin : x.IsFinite) (bounded : x.IsBounded R)
    (χ : L → ℝ) : ∃ z : RealFiltration L, z.HasIntegerJumps R ∧ z.StepsIn (range x.step) ∧
      lovasz χ x ≤ lovasz χ z ∧ dist x z ≤ √(mass L) := by
  have best (k : ℤ) : ∃ b ∈ Ioc (k - 1 : ℝ) k, ∀ a ∈ Ioc (k - 1 : ℝ) k, χ (x.step a) ≤
      χ (x.step b) := by
    simpa only [exists_mem_image, forall_mem_image] using! exists_max_image
      (x.step '' Ioc (k - 1 : ℝ) k) χ (fin.subset (image_subset_range ..)) (by simp)
  choose b mem max using best
  have steps : (bounded.roundAt mem).StepsIn (range x.step) := fun _ => mem_range_self _
  refine ⟨_, bounded.hasIntegerJumps_roundAt mem, steps, ?_, bounded.dist_roundAt_le mem⟩
  exact integral_mono (fin.integrable_layerCakeIntegrand χ)
    ((steps.isFinite fin).integrable_layerCakeIntegrand χ)
    fun a => sub_le_sub_right (max ⌈a⌉ a (Int.ceil_eq_iff.1 rfl)) _

protected theorem smul_inf (c : ℝ≥0) (x y : RealFiltration L) : c • (x ⊓ y) = c • x ⊓ c • y := by
  obtain rfl | ne := eq_or_ne c 0
  · simp [RealFiltration.zero_smul]
  · exact ext fun _ => by simp [step_inf, step_smul ne]

theorem relVal_smul (c : ℝ≥0) (x y : RealFiltration L) :
    relVal (c • x) (c • y) = c * relVal x y := by
  simp [relVal, val_eq_mean, ← RealFiltration.smul_inf, mean_smul, mul_sub]

theorem integral_mul_layerCakeIntegrand_eq_sum {χ : L → ℝ} (bot : χ ⊥ = 0)
    (ceil : ∀ a : ℝ, χ (x.step ⌈a⌉) = χ (x.step a)) (low : ∀ a ≤ (-R : ℝ), χ (x.step a) = χ ⊤)
    (high : ∀ a > (R : ℝ), χ (x.step a) = 0) {w : ℝ → ℝ} (hw : Continuous w) :
    ∫ a, w a * layerCakeIntegrand χ x.step a =
      ∑ j ∈ Finset.range (2 * R), (∫ a in (R - j - 1)..(R - j), w a) * χ (x.step (R - j)) -
        (∫ a in -R..0, w a) * χ ⊤ := by
  let box (p q : ℝ) := (Ioc p q).indicator w
  have boxes (a) : w a * layerCakeIntegrand χ x.step a =
      ∑ j ∈ Finset.range (2 * R), box (R - j - 1) (R - j) a * χ (x.step (R - j)) -
        box (-R) 0 a * χ ⊤ := by
    have unit (j : ℕ) : a ∈ Ioc (R - j - 1 : ℝ) (R - j) ↔ ⌈a⌉ = R - j := by simp [Int.ceil_eq_iff]
    have range : a ∈ Ioc (-R : ℝ) R ↔ ⌈a⌉ ∈ Ioc (-R : ℤ) R := by simp [Int.lt_ceil, Int.ceil_le]
    simp only [box, indicator_apply, unit, layerCakeIntegrand, apply_ite χ, bot]
    by_cases inside : a ∈ Ioc (-R : ℝ) R
    ·
      obtain ⟨j, top⟩ : ∃ j : ℕ, ⌈a⌉ = R - j := ⟨(R - ⌈a⌉).toNat, by grind⟩
      simp [top, show j < 2 * R by grind, ← ceil a, inside.1, mul_sub]
    ·
      rw [Finset.sum_eq_zero (by grind)]
      grind [R.cast_nonneg (α := ℝ)]
  have integrable (p q c) : Integrable (box p q · * c) :=
    (hw.integrableOn_Ioc.integrable_indicator measurableSet_Ioc).mul_const c
  simp only [boxes, integral_sub, integral_finsetSum, integrable_finsetSum, integrable,
    implies_true]
  simp [box, integral_mul_const, integral_indicator, intervalIntegral.integral_of_le]

theorem lovasz_eq_sum_of_apply_ceil {χ : L → ℝ} (bot : χ ⊥ = 0)
    (ceil : ∀ a : ℝ, χ (x.step ⌈a⌉) = χ (x.step a)) (low : ∀ a ≤ (-R : ℝ), χ (x.step a) = χ ⊤)
    (high : ∀ a > (R : ℝ), χ (x.step a) = 0) :
    lovasz χ x = ∑ j ∈ Finset.range (2 * R), χ (x.step (R - j)) - R * χ ⊤ := by
  simpa [lovasz] using integral_mul_layerCakeIntegrand_eq_sum bot ceil low high continuous_one

namespace HasIntegerJumps

theorem isFinite (hx : x.HasIntegerJumps R) : x.IsFinite := by
  refine StepsIn.isFinite (fun a => ?_)
    ((toFinite {⊤, ⊥}).union ((finite_Ioc (-R : ℤ) R).image fun k : ℤ => x.step k))
  by_cases mem : a ∈ Ioc (-R : ℝ) R
  · exact .inr ⟨⌈a⌉, by simpa [Int.lt_ceil, Int.ceil_le] using mem, hx.step_ceil a⟩
  · grind [hx.isBounded.step_eq_ite_of_notMem_Ioc mem]

theorem zero : (0 : RealFiltration L).HasIntegerJumps 0 where
  step_ceil a := by simp [step_zero, Int.ceil_le]
  isBounded := isInterleaved_self 0 (Nat.cast_nonneg 0)

theorem mono (hx : x.HasIntegerJumps R) (le : R ≤ S) : x.HasIntegerJumps S :=
  ⟨hx.step_ceil, hx.isBounded.mono (mod_cast le)⟩

theorem inf (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R) : (x ⊓ y).HasIntegerJumps R where
  step_ceil := by simp [step_inf, hx.step_ceil, hy.step_ceil]
  isBounded := ⟨le_inf hx.isBounded.1 hy.isBounded.1, inf_le_of_left_le hx.isBounded.2⟩

theorem natCast_smul (hx : x.HasIntegerJumps R) (n : ℕ) :
    ((n : ℝ≥0) • x).HasIntegerJumps (n * R) := by
  obtain rfl | pos := n.eq_zero_or_pos
  · simpa [EuclideanCone.zero_smul] using zero
  refine ⟨fun a => ?_, by simpa using hx.isBounded.smul n⟩
  have ceil : ⌈(⌈a⌉ / n : ℝ)⌉ = ⌈a / n⌉ := eq_of_forall_ge_iff fun k => by
    simp only [Int.ceil_le, div_le_iff₀ (Nat.cast_pos.2 pos : (0 : ℝ) < n)]
    exact_mod_cast Int.ceil_le
  simp [step_smul, pos.ne', ← hx.step_ceil (_ / _), ceil]

theorem lovasz_eq_sum (hx : x.HasIntegerJumps R) {χ : L → ℝ} (bot : χ ⊥ = 0) :
    lovasz χ x = ∑ j ∈ Finset.range (2 * R), χ (x.step (R - j)) - R * χ ⊤ :=
  lovasz_eq_sum_of_apply_ceil bot (fun a => by rw [hx.step_ceil])
    (fun a low => by rw [hx.isBounded.top a low]) fun a high => by rw [hx.isBounded.bot a high, bot]

theorem mean_eq_sum (hx : x.HasIntegerJumps R) :
    x.mean = ∑ j ∈ Finset.range (2 * R), val (x.step (R - j)) - R * mass L :=
  hx.lovasz_eq_sum val_bot

theorem relVal_eq_sum (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R) :
    relVal x y = ∑ j ∈ Finset.range (2 * R), relVal (x.step (R - j)) (y.step (R - j)) := by
  simp [relVal, val_eq_mean, hx.mean_eq_sum, (hx.inf hy).mean_eq_sum, step_inf]

theorem abs_mean_le (mass_eq : mass L = 1) (hx : x.HasIntegerJumps R) : |x.mean| ≤ R := by
  simpa [abs_le, mean_translate, mass_eq] using mean_mono.mapsTo_Icc hx.isBounded

theorem norm_sq_eq_sum (hx : x.HasIntegerJumps R) : ‖x‖ ^ 2 =
    ∑ j ∈ Finset.range (2 * R), (2 * (R - j) - 1) * val (x.step (R - j)) + R ^ 2 * mass L := by
  have unit (c : ℝ) : 2 * ∫ a in (c - 1)..c, a = 2 * c - 1 := by grind [integral_id]
  have negative : 2 * ∫ a in (-R : ℝ)..0, a = -R ^ 2 := by grind [integral_id]
  have moment := integral_mul_layerCakeIntegrand_eq_sum val_bot (fun a => by rw [hx.step_ceil])
    (fun a low => by rw [hx.isBounded.top a low])
    (fun a high => by rw [hx.isBounded.bot a high, val_bot]) continuous_id'
  rw [norm_def, dist_zero_sq_eq_integral, moment, mul_sub, Finset.mul_sum]
  simp only [← mul_assoc, unit, negative, neg_mul, sub_neg_eq_add, val_top]

end HasIntegerJumps

section Dense

variable {K : Sublattice L} (dense : Dense (K : Set L)) (top : ⊤ ∈ K) (bot : ⊥ ∈ K)
include dense top bot

theorem HasIntegerJumps.mem_closure (hx : x.HasIntegerJumps R) :
    x ∈ closure {y | y.HasIntegerJumps R ∧ y.StepsIn K} := by
  let s (κ : ℤ → L) (k : ℤ) := if k ≤ -R then ⊤ else (Finset.Icc k R).sup κ
  have anti (κ) : Antitone (s κ) := fun k l le => by
    grind [le_top, Finset.sup_mono (Finset.Icc_subset_Icc_left le)]
  let Φ (κ) := ofInt (anti κ) (m := -R) (n := R + 1) (if_pos le_rfl)
    ((if_neg (by omega)).trans (by simp))
  have integer (κ) : (Φ κ).HasIntegerJumps R := hasIntegerJumps_ofInt ..
  have levels (k) : Continuous (s · k) := continuous_const.if_const _ (by fun_prop)
  have continuous : Continuous Φ := continuous_iff_continuousAt.2 fun κ =>
    tendsto_of_tendsto_step (.of_forall fun a => (levels ⌈a⌉).tendsto κ) <|
      .of_forall fun a κ => mem_uIcc_of_le ((integer κ).isBounded.1 a) ((integer κ).isBounded.2 a)
  have steps (κ) (mem : κ ∈ univ.pi fun _ => K) : (Φ κ).StepsIn K := fun a =>
    ite_mem.2 ⟨fun _ => top, fun _ => Finset.sup_mem _ bot K.supClosed _ _ fun i _ => mem i trivial⟩
  have join (k : ℤ) : (Finset.Icc k R).sup (x.step ·) = x.step k := by
    refine le_antisymm (by simp +contextual [x.antitone_step _]) ?_
    obtain low | high := le_or_gt k R
    · exact Finset.le_sup_of_le (Finset.left_mem_Icc.2 low) le_rfl
    · simp [hx.isBounded.bot k (mod_cast high)]
  have fixed : Φ (x.step ·) = x := ext fun a => hx.step_ceil a ▸
    ite_eq_iff'.2 ⟨fun low => (hx.isBounded.top _ (mod_cast low)).symm, fun _ => join ⌈a⌉⟩
  rw [← fixed]
  exact map_mem_closure continuous (dense_pi univ (fun _ _ => dense) _)
    fun κ mem => ⟨integer κ, steps κ mem⟩

theorem exists_hasIntegerJumps_and_stepsIn (x : RealFiltration L) :
    ∃ y R, HasIntegerJumps y R ∧ y.StepsIn K ∧ dist x y ≤ 1 + √(mass L) + 1 := by
  obtain ⟨R, cut : dist (x.truncate R) x < 1⟩ := (Metric.tendsto_nhds.1
    (x.tendsto_truncate.comp tendsto_natCast_atTop_atTop) 1 one_pos).exists
  have bounded : (x.truncate R).IsBounded R := x.isBounded_truncate R
  obtain ⟨y, ⟨integer, steps⟩, near : dist bounded.roundDown y < 1⟩ := Metric.mem_closure_iff.1
    ((bounded.hasIntegerJumps_roundAt _).mem_closure dense top bot) 1 one_pos
  refine ⟨y, R, integer, steps, ?_⟩
  grw [dist_triangle4 x (x.truncate R) bounded.roundDown, dist_comm x, cut, bounded.dist_roundAt_le,
    near]

theorem dense_isFinite_and_stepsIn :
    Dense {y : RealFiltration L | y.IsFinite ∧ y.StepsIn K ∧ ∃ R, y.IsBounded R} := by
  refine fun x => Metric.mem_closure_iff.2 fun ε pos => ?_
  obtain ⟨t, t_pos, small⟩ := exists_pos_mul_lt pos (1 + √(mass L) + 1)
  lift t to ℝ≥0 using t_pos.le
  obtain ⟨y, R, integer, steps, near⟩ := exists_hasIntegerJumps_and_stepsIn dense top bot (t⁻¹ • x)
  refine ⟨t • y, ⟨integer.isFinite.smul t, steps.smul top bot t, _, integer.isBounded.smul t⟩, ?_⟩
  grw [← smul_inv_smul₀ (mod_cast t_pos.ne' : t ≠ 0) x, dist_smul_smul, near, mul_comm, small]

end Dense

theorem dense_isFinite : Dense {x : RealFiltration L | x.IsFinite} :=
  (dense_isFinite_and_stepsIn (K := ⊤) dense_univ trivial trivial).mono fun _ => And.left

end RealFiltration
