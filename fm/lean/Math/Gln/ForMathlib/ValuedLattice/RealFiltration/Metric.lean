import Gln.ForMathlib.ValuedLattice.RealFiltration.Basic
later_mathlib

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal

class IsSortingLattice (X : Type*) [MetricSpace X] [Lattice X] : Prop where
  sort (x x' y y' : X) :
    dist (x ⊓ y) (x' ⊓ y') ^ 2 + dist (x ⊔ y) (x' ⊔ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2

namespace IsSortingLattice

variable {X X' : Type*} [MetricSpace X] [Lattice X] [IsSortingLattice X] [MetricSpace X']
  [Lattice X'] [IsSortingLattice X'] {x y z : X}

theorem dist_inf_le (x x' y y' : X) : dist (x ⊓ y) (x' ⊓ y') ≤ dist x x' + dist y y' :=
  le_of_sq_le_sq ((le_of_add_le_of_nonneg_left (sort ..) (sq_nonneg _)).trans
    (pow_add_pow_le dist_nonneg dist_nonneg two_ne_zero)) (by positivity)

theorem dist_sup_le (x x' y y' : X) : dist (x ⊔ y) (x' ⊔ y') ≤ dist x x' + dist y y' :=
  le_of_sq_le_sq ((le_of_add_le_of_nonneg_right (sort ..) (sq_nonneg _)).trans
    (pow_add_pow_le dist_nonneg dist_nonneg two_ne_zero)) (by positivity)

instance (priority := 100) : TopologicalLattice X := .of_dist_le dist_sup_le dist_inf_le

instance (priority := 100) : OrderClosedTopology X :=
  ⟨by simpa only [← inf_eq_left] using isClosed_eq continuous_inf continuous_fst⟩

theorem dist_sq_add_dist_sq_le (hxy : x ≤ y) (hyz : y ≤ z) :
    dist x y ^ 2 + dist y z ^ 2 ≤ dist x z ^ 2 := by
  simpa [hxy, hyz] using sort x z y y

theorem dist_le_of_mem_Icc {m M : X} (hx : x ∈ Icc m M) (hy : y ∈ Icc m M) :
    dist x y ≤ dist m M := by
  have low : dist x y ^ 2 ≤ dist m x ^ 2 + dist m y ^ 2 := by
    simpa [hx.1, hy.1, dist_comm] using sort x m m y
  have high : dist x y ^ 2 ≤ dist x M ^ 2 + dist y M ^ 2 := by
    simpa [hx.2, hy.2, dist_comm] using sort x M M y
  refine le_of_sq_le_sq ?_ dist_nonneg
  linarith [dist_sq_add_dist_sq_le hx.1 hx.2, dist_sq_add_dist_sq_le hy.1 hy.2]

theorem dist_inf_sup (x y : X) : dist (x ⊓ y) (x ⊔ y) = dist x y := by
  refine (le_of_sq_le_sq ?_ dist_nonneg).antisymm (dist_le_of_mem_Icc left_mem_uIcc right_mem_uIcc)
  have nearer (w : X) :
      dist w (x ⊓ y) ^ 2 + dist w (x ⊔ y) ^ 2 ≤ dist w x ^ 2 + dist w y ^ 2 := by
    simpa using sort w x w y
  grind [nearer x, nearer y, nearer (x ⊓ y), nearer (x ⊔ y), dist_comm, dist_self]

theorem map_sup_and_inf {φ : X → X'} (mono : Monotone φ) (hφ : ∀ x y, dist (φ x) (φ y) ≤ dist x y)
    (kept : dist x y ≤ dist (φ x) (φ y)) : φ (x ⊔ y) = φ x ⊔ φ y ∧ φ (x ⊓ y) = φ x ⊓ φ y := by
  have ends : dist (φ (x ⊓ y)) (φ (x ⊔ y)) ^ 2 ≤ dist (φ x) (φ y) ^ 2 := by
    grw [hφ, dist_inf_sup, kept]
  have upper := dist_sq_add_dist_sq_le inf_le_sup (mono.le_map_sup x y)
  have lower :=
    dist_sq_add_dist_sq_le (mono.map_inf_le x y) (inf_le_sup.trans (mono.le_map_sup x y))
  rw [dist_inf_sup, dist_comm (φ x ⊔ φ y)] at upper
  constructor <;> rw [← dist_eq_zero, ← sq_nonpos_iff] <;>
    linarith [sq_nonneg (dist (φ (x ⊔ y)) (φ x ⊔ φ y)), sq_nonneg (dist (φ (x ⊓ y)) (φ x ⊓ φ y))]

end IsSortingLattice

open IsSortingLattice

theorem MeasureTheory.Integrable.comp_linear {f : ℝ × ℝ → ℝ} (hf : Integrable f) (α β γ δ : ℝ)
    (pos : 0 < α * δ - β * γ) : let g (q : ℝ × ℝ) := f (α * q.1 + β * q.2, γ * q.1 + δ * q.2)
    Integrable g ∧ ∫ q, g q = (∫ q, f q) / (α * δ - β * γ) := by
  let A := Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![α, β; γ, δ]
  have image : volume.map A = ENNReal.ofReal (α * δ - β * γ)⁻¹ • volume := by
    simpa [A, abs_of_pos pos] using
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume (f := A) (by simpa [A] using pos.ne')
  have integrable : Integrable f (volume.map A) := image ▸ hf.smul_measure ENNReal.ofReal_ne_top
  have integral : ∫ q, f (A q) = (∫ q, f q) / (α * δ - β * γ) := by
    simp [← integral_map (by fun_prop) integrable.1, image, pos.le, div_eq_inv_mul]
  simpa [A, Matrix.toLin_finTwoProd, Function.comp_def] using
    And.intro (integrable.comp_measurable (by fun_prop)) integral

open Real in
theorem Real.integral_posPart_mul_exp (C : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ a, (|a| - R)⁺ * exp (C - |a|) = 2 * exp (C - R) := by
  let g (a : ℝ) := (a - R)⁺ * exp (C - a)
  calc _ = 2 * ∫ a in Ioi 0, g a := integral_comp_abs
    _ = 2 * ∫ a, g a := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) fun a (low : ¬0 < a) => by
          simp [g, (not_lt.1 low).trans hR]]
    _ = 2 * ∫ a, exp (C - R) * (Ioi 0).indicator (fun a => exp (-a) * a) a := by
        rw [← integral_add_right_eq_self g R]
        congr with a
        obtain le | lt := le_or_gt a 0
        · simp [g, le]
        · simp [g, lt, lt.le, exp_sub, exp_add, exp_neg, field]
    _ = _ := by
        have gamma : ∫ a in Ioi 0, exp (-a) * a = 1 := by
          simpa [show (2 : ℝ) - 1 = 1 by norm_num] using (Gamma_eq_integral two_pos).symm
        rw [integral_const_mul, integral_indicator measurableSet_Ioi, gamma, mul_one]

variable {L : Type*} [CompleteMetricLattice L] {s : ℝ → L}

theorem MetricLattice.mul_layerCakeIntegrand_nonneg (a : ℝ) :
    0 ≤ a * layerCakeIntegrand val s a := by
  grind [layerCakeIntegrand, mul_nonneg_iff, val_nonneg, val_le_mass (s a), val_top, val_bot]

theorem Antitone.integrable_mul_of_tails_le_exp (anti : Antitone s) {C : ℝ}
    (tails : ∀ a, |layerCakeIntegrand val s a| ≤ Real.exp (C - |a|)) :
    Integrable fun a => a * layerCakeIntegrand val s a :=
  anti.integrable_mul_of_abs_le
    (.of_integral_ne_zero ((Real.integral_posPart_mul_exp C le_rfl).trans_ne (by positivity)))
    (.of_forall fun a => by grw [abs_mul, tails, sub_zero, posPart_of_nonneg (abs_nonneg a)])

namespace RealFiltration

variable (x y z : RealFiltration L)

noncomputable def levelGap (q : ℝ × ℝ) : ℝ :=
  if q.2 < q.1 then relVal (x.step q.1) (y.step q.2) else relVal (y.step q.2) (x.step q.1)

theorem levelGap_nonneg (q : ℝ × ℝ) : 0 ≤ levelGap x y q :=
  ite_nonneg (relVal_nonneg ..) (relVal_nonneg ..)

theorem measurable_levelGap : Measurable (levelGap x y) := by
  have left : StronglyMeasurable fun q : ℝ × ℝ => x.step q.1 :=
    x.antitone_step.stronglyMeasurable_of_val.comp_measurable measurable_fst
  have right : StronglyMeasurable fun q : ℝ × ℝ => y.step q.2 :=
    y.antitone_step.stronglyMeasurable_of_val.comp_measurable measurable_snd
  exact .ite (measurableSet_lt measurable_snd measurable_fst)
    (continuous_relVal.comp_stronglyMeasurable (left.prodMk right)).measurable
    (continuous_relVal.comp_stronglyMeasurable (right.prodMk left)).measurable

theorem levelGap_swap : levelGap x y ∘ Prod.swap =ᵐ[volume] levelGap y x := by
  have off : ∀ᵐ q : ℝ × ℝ, q.2 ≠ q.1 :=
    (Measure.ae_prod_iff_ae_ae (by measurability)).2 (.of_forall fun a => Measure.ae_ne _ a)
  exact off.mono fun q ne => by grind [levelGap]

theorem integrable_and_integral_levelGap_truncate (R : ℝ≥0) (a : ℝ) :
    let g (b) := levelGap x (x.truncate R) (a, b)
    Integrable g ∧ ∫ b, g b = (|a| - R)⁺ * |layerCakeIntegrand val x.step a| := by
  let I : Set ℝ := if a ≤ 0 then Icc a (-R) else Ioo R a
  have gap (b) : levelGap x (x.truncate R) (a, b) =
      I.indicator (fun _ => |layerCakeIntegrand val x.step a|) b := by
    by_cases mem : b ∈ I
    ·
      grind [levelGap, step_truncate, abs_layerCakeIntegrand_val, indicator_of_mem, R.coe_nonneg]
    ·
      have higher_le : if b < a then x.step a ≤ (x.truncate R).step b
          else (x.truncate R).step b ≤ x.step a := by
        grind [step_truncate, x.antitone_step, Antitone, le_top, bot_le, R.coe_nonneg]
      grind [levelGap, relVal_eq_zero_iff, indicator_of_notMem]
  have measurable : MeasurableSet I := .ite' (by simp) (by simp)
  have length : volume I = .ofReal (|a| - R) := by grind [Real.volume_Icc, Real.volume_Ioo]
  simp [gap, integrable_indicator_iff, measurable, Measure.real, length, ENNReal.toReal_ofReal',
    posPart_def]

theorem levelGap_le_add {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (sum : l + m = 1) (a b : ℝ) :
    levelGap x z (a, b) ≤ levelGap x y (a, m * a + l * b) + levelGap y z (m * a + l * b, b) := by
  set c := m * a + l * b
  have between : (c < a ↔ b < a) ∧ (b < c ↔ b < a) := by
    have first : a - c = l * (a - b) := by linear_combination -a * sum
    have second : c - b = m * (a - b) := by linear_combination b * sum
    simp only [← sub_pos (a := a), ← sub_pos (a := c), first, second, mul_pos_iff_of_pos_left, hl,
      hm, and_self]
  simp only [levelGap, between]
  split_ifs
  · exact relVal_triangle ..
  · exact (relVal_triangle ..).trans_eq (add_comm ..)

variable {x y z} in
theorem integrable_and_integral_levelGap_le {l m : ℝ} (hl : 0 < l) (hm : 0 < m) (sum : l + m = 1)
    (hxy : Integrable (levelGap x y)) (hyz : Integrable (levelGap y z)) :
    Integrable (levelGap x z) ∧
      ∫ q, levelGap x z q ≤ (∫ q, levelGap x y q) / l + (∫ q, levelGap y z q) / m := by
  let c (q : ℝ × ℝ) := m * q.1 + l * q.2
  have ⟨first, first_eq⟩ : Integrable (fun q => levelGap x y (q.1, c q)) ∧
      ∫ q, levelGap x y (q.1, c q) = (∫ q, levelGap x y q) / l := by
    simpa using hxy.comp_linear 1 0 m l (by simpa)
  have ⟨second, second_eq⟩ : Integrable (fun q => levelGap y z (c q, q.2)) ∧
      ∫ q, levelGap y z (c q, q.2) = (∫ q, levelGap y z q) / m := by
    simpa using hyz.comp_linear m l 0 1 (by simpa)
  have le (q : ℝ × ℝ) := levelGap_le_add x y z hl hm sum q.1 q.2
  have integrable : Integrable (levelGap x z) := (first.add second).mono_nonneg
    (measurable_levelGap ..).aestronglyMeasurable (.of_forall (levelGap_nonneg x z)) (.of_forall le)
  refine ⟨integrable, ?_⟩
  grw [integral_mono integrable (first.add second) le, integral_add' first second, first_eq,
    second_eq]

theorem integrable_levelGap : Integrable (levelGap x y) := by
  have to_zero (x : RealFiltration L) : Integrable (levelGap x 0) := by
    have line (a) : Integrable (levelGap x 0 ⟨a, ·⟩) ∧
        ∫ b, levelGap x 0 (a, b) = |a * layerCakeIntegrand val x.step a| := by
      simpa [truncate, const_zero] using x.integrable_and_integral_levelGap_truncate 0 a
    have outer : Integrable fun a => ∫ b, ‖levelGap x 0 (a, b)‖ := by
      simpa only [Real.norm_of_nonneg (levelGap_nonneg ..), line] using x.integrable_mul.abs
    exact (integrable_prod_iff (measurable_levelGap ..).aestronglyMeasurable).2
      ⟨.of_forall fun a => (line a).1, outer⟩
  have from_zero : Integrable (levelGap 0 y) := (to_zero y).swap.congr (levelGap_swap y 0)
  exact (integrable_and_integral_levelGap_le one_half_pos one_half_pos (add_halves 1) (to_zero x)
    from_zero).1

theorem integral_levelGap_comm : ∫ q, levelGap x y q = ∫ q, levelGap y x q :=
  (integral_prod_swap _).symm.trans (integral_congr_ae (levelGap_swap x y))

@[irreducible] noncomputable instance instDist : Dist (RealFiltration L) :=
  ⟨fun x y => √(2 * ∫ q, levelGap x y q)⟩

unseal instDist

protected theorem dist_nonneg : 0 ≤ dist x y := Real.sqrt_nonneg _

theorem dist_sq_eq_integral : dist x y ^ 2 = 2 * ∫ q, levelGap x y q :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg (levelGap_nonneg x y)))

theorem dist_truncate_sq_eq_integral (R : ℝ≥0) : dist x (x.truncate R) ^ 2 =
    2 * ∫ a : ℝ, (|a| - R)⁺ * |layerCakeIntegrand val x.step a| := by
  simp only [dist_sq_eq_integral, ← (x.integrable_and_integral_levelGap_truncate R _).2]
  exact congrArg _ (integral_prod _ (integrable_levelGap ..))

theorem dist_zero_sq_eq_integral : dist x 0 ^ 2 = 2 * ∫ a, a * layerCakeIntegrand val x.step a := by
  simpa [truncate, const_zero, ← abs_mul, abs_of_nonneg, mul_layerCakeIntegrand_nonneg] using
    x.dist_truncate_sq_eq_integral 0

theorem dist_truncate_sq_le {C : ℝ}
    (tails : ∀ a, |layerCakeIntegrand val x.step a| ≤ Real.exp (C - |a|)) (R : ℝ≥0) :
    dist x (x.truncate R) ^ 2 ≤ 4 * Real.exp (C - R) := by
  let g (a : ℝ) := (|a| - R)⁺ * Real.exp (C - |a|)
  have total : ∫ a, g a = 2 * Real.exp (C - R) := Real.integral_posPart_mul_exp C R.coe_nonneg
  have le : ∫ a : ℝ, (|a| - R)⁺ * |layerCakeIntegrand val x.step a| ≤ ∫ a, g a :=
    integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      (.of_integral_ne_zero (total.trans_ne (by positivity)))
      (.of_forall fun a => mul_le_mul_of_nonneg_left (tails a) (posPart_nonneg _))
  linear_combination x.dist_truncate_sq_eq_integral R + 2 * le + 2 * total

theorem relVal_mul_sq_le (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    relVal (x.step (a + r)) (y.step a) * r ^ 2 ≤ dist x y ^ 2 := by
  let I := Icc a (a + r)
  have le : ∀ q ∈ I ×ˢ I, relVal (x.step (a + r)) (y.step a) ≤ levelGap x y q + levelGap y x q := by
    intro q ⟨left, right⟩
    simp only [levelGap]
    split_ifs
    · exact le_add_of_le_of_nonneg (relVal_mono (x.antitone_step left.2) (y.antitone_step right.1))
        (relVal_nonneg ..)
    · exact le_add_of_nonneg_of_le (relVal_nonneg ..)
        (relVal_mono (x.antitone_step right.2) (y.antitone_step left.1))
  calc _ = relVal (x.step (a + r)) (y.step a) * volume.real (I ×ˢ I) := by
        simp [I, Measure.volume_eq_prod, hr, sq, -Icc_prod_Icc]
    _ ≤ ∫ q, (levelGap x y + levelGap y x) q :=
        ((x.integrable_levelGap y).add (y.integrable_levelGap x)).mul_measureReal_le_integral
          (fun _ => add_nonneg (levelGap_nonneg ..) (levelGap_nonneg ..)) (by measurability)
          (isCompact_Icc.prod isCompact_Icc).measure_ne_top le
    _ = _ := by
        simp only [integral_add', integrable_levelGap, y.integral_levelGap_comm x,
          dist_sq_eq_integral, two_mul]

noncomputable instance instMetricSpace : MetricSpace (RealFiltration L) :=
  have comm (x y : RealFiltration L) : dist x y = dist y x :=
    congr(√(2 * $(integral_levelGap_comm x y)))
  have le {x y : RealFiltration L} (zero : dist x y = 0) : x ≤ y :=
    le_of_step_add_le fun a r pos => relVal_nonpos_iff.1 <| nonpos_of_mul_nonpos_left
      (by simpa [zero] using x.relVal_mul_sq_le y a pos.le) (sq_pos_of_pos pos)
  { dist_self x := by
      have gap (q) : levelGap x x q = 0 := by
        grind [levelGap, relVal_eq_zero_iff, x.antitone_step, Antitone]
      simpa [gap] using x.dist_sq_eq_integral x
    dist_comm := comm
    dist_triangle x y z := le_add_of_forall_lt fun l hl m hm => by
      have l_pos := (x.dist_nonneg y).trans_lt hl
      have m_pos := (y.dist_nonneg z).trans_lt hm
      refine le_of_sq_le_sq ?_ (by positivity)
      calc _ ≤ dist x y ^ 2 / (l / (l + m)) + dist y z ^ 2 / (m / (l + m)) := by
            simp only [dist_sq_eq_integral, mul_div_assoc, ← mul_add]
            gcongr
            exact (integrable_and_integral_levelGap_le (by positivity) (by positivity) (by field)
              (x.integrable_levelGap y) (y.integrable_levelGap z)).2
        _ ≤ l ^ 2 / (l / (l + m)) + m ^ 2 / (m / (l + m)) := by
            gcongr <;> exact RealFiltration.dist_nonneg ..
        _ = _ := by field
    eq_of_dist_eq_zero zero := (le zero).antisymm (le ((comm ..).trans zero)) }

instance : IsSortingLattice (RealFiltration L) where
  sort x x' y y' := by
    have gaps (q) : levelGap (x ⊓ y) (x' ⊓ y') q + levelGap (x ⊔ y) (x' ⊔ y') q ≤
        levelGap x x' q + levelGap y y' q := by
      simp only [levelGap]
      split_ifs <;> exact relVal_inf_add_relVal_sup_le ..
    simp only [dist_sq_eq_integral, ← mul_add, ← integral_add, integrable_levelGap]
    grw [integral_mono _ _ gaps] <;> exact (integrable_levelGap ..).add (integrable_levelGap ..)

variable {x y z} in
theorem tendsto_of_tendsto_step {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → RealFiltration L} (lim : ∀ᵐ a, Tendsto (w · |>.step a) l (𝓝 (x.step a)))
    (between : ∀ᵐ a, ∀ i, (w i).step a ∈ uIcc (y.step a) (z.step a)) : Tendsto w l (𝓝 x) := by
  have bound (i) : ∀ᵐ q, ‖levelGap (w i) x q‖ ≤ levelGap (y ⊔ z) x q + levelGap (y ⊓ z) x q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae between] with q between
    rw [Real.norm_of_nonneg (levelGap_nonneg ..), levelGap, levelGap, levelGap]
    split_ifs
    · exact le_add_of_le_of_nonneg (relVal_mono (between i).2 le_rfl) (relVal_nonneg ..)
    · exact le_add_of_nonneg_of_le (relVal_nonneg ..) (relVal_mono le_rfl (between i).1)
  have gaps : ∀ᵐ q, Tendsto (fun i => levelGap (w i) x q) l (𝓝 (levelGap x x q)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae lim] with q lim
    simp only [levelGap]
    split_ifs
    · exact lim.relVal tendsto_const_nhds
    · exact tendsto_const_nhds.relVal lim
  have integrals := tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun _ => (integrable_levelGap ..).1) (.of_forall bound)
      ((integrable_levelGap ..).add (integrable_levelGap ..)) gaps
  rw [tendsto_iff_dist_tendsto_zero, ← dist_self x]
  exact (integrals.const_mul 2).sqrt

theorem tendsto_truncate : Tendsto x.truncate atTop (𝓝 x) := by
  have late (a : ℝ) : ∀ᶠ R in atTop, x.step a = (x.truncate R).step a :=
    (eventually_gt_atTop ‖a‖₊).mono fun R (lt : |a| < R) => by grind [step_truncate]
  have between (a R) : (x.truncate R).step a ∈ uIcc (step 0 a) (x.step a) := by
    grind [step_truncate, step_zero, left_mem_uIcc, right_mem_uIcc, R.coe_nonneg]
  exact tendsto_of_tendsto_step (.of_forall fun a => tendsto_const_nhds.congr' (late a))
    (.of_forall between)

theorem exists_tendsto_of_monotone_or_antitone {w : ℕ → RealFiltration L}
    (mono : Monotone w ∨ Antitone w) (bounded : Bornology.IsBounded (range w)) :
    ∃ z, Tendsto w atTop (𝓝 z) := by
  have steps (a) : ∃ S, Tendsto (w · |>.step a) atTop (𝓝 S) ∧
      ∀ n, (w n).step a ∈ uIcc ((w 0).step a) S := by
    obtain mono | anti := mono
    · exact ⟨_, tendsto_atTop_iSup fun _ _ le => mono le a,
        fun n => mem_uIcc_of_le (mono n.zero_le a) (le_iSup (w · |>.step a) n)⟩
    · exact ⟨_, tendsto_atTop_iInf fun _ _ le => anti le a,
        fun n => mem_uIcc_of_ge (iInf_le (w · |>.step a) n) (anti n.zero_le a)⟩
  choose s lim between using steps
  have anti : Antitone s :=
    fun a b le => le_of_tendsto_of_tendsto' (lim b) (lim a) fun n => (w n).antitone_step le
  let t (a : ℝ) := ⨅ b ∈ Iio a, s b
  have left (a) : ⨅ b ∈ Iio a, t b ≤ t a := le_iInf₂ fun c (lt : c < a) =>
    have ⟨b, low, high⟩ := exists_between lt
    iInf₂_le_of_le b high (iInf₂_le c low)
  have agree : ∀ᵐ a, s a = t a := by
    filter_upwards [anti.countable_not_continuousAt_of_val.ae_notMem volume] with a continuous
    exact anti.eq_iInf_of_tendsto (not_not.1 continuous).continuousWithinAt
  obtain ⟨C, le⟩ := bounded.subset_closedBall 0
  have moments (n) : ∫⁻ a, ‖a * layerCakeIntegrand val (w n).step a‖ₑ ≤ .ofReal (C ^ 2 / 2) := by
    grw [← ofReal_integral_norm_eq_lintegral_enorm (w n).integrable_mul,
      ← Metric.mem_closedBall.1 (le (mem_range_self n)), dist_zero_sq_eq_integral]
    simp [← abs_mul, abs_of_nonneg, mul_layerCakeIntegrand_nonneg]
  have steps : ∀ᵐ a, Tendsto (w · |>.step a) atTop (𝓝 (t a)) := agree.mono fun a eq => eq ▸ lim a
  have layers : ∀ᵐ a, Tendsto (fun n => a * layerCakeIntegrand val (w n).step a) atTop
      (𝓝 (a * layerCakeIntegrand val t a)) :=
    steps.mono fun a lim => (((continuous_val.tendsto _).comp lim).sub_const _).const_mul a
  have moment := integrable_of_tendsto layers (w · |>.integrable_mul.1) <|
    ne_top_of_le_ne_top (by simp) (liminf_le_of_frequently_le' (.of_forall moments))
  let z : RealFiltration L := ⟨t, fun _ _ le => biInf_mono (Iio_subset_Iio le), left, moment⟩
  exact ⟨z, tendsto_of_tendsto_step steps (agree.mono fun a (eq : _ = z.step a) => eq ▸ between a)⟩

instance instCompleteSpace : CompleteSpace (RealFiltration L) :=
  completeSpace_of_monotone_or_antitone
    (fun x y z => by simpa using IsSortingLattice.dist_sup_le x x y z) fun mono cauchy =>
      exists_tendsto_of_monotone_or_antitone mono cauchy.isBounded_range

end RealFiltration

