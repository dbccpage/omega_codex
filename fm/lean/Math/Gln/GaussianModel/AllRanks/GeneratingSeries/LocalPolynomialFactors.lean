import Gln.GaussianModel.AllRanks.GeneratingSeries.Theta
import Gln.GaussianModel.AllRanks.GeneratingSeries.Bracket
import Gln.GaussianModel.AllRanks.Zeros.GeneratingSeriesHypotheses
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.LevelChange
import Gln.GaussianModel.AllRanks.Chart.Tails

noncomputable section

namespace Grand.Series

open Limit Tube Label Ample MeasureTheory
open Chain (shrink)
open scoped SchwartzMap Classical

variable {n d M M' : ℕ} [HasField n] {P ι : Type} [Setting n P] {N N' : Window} {j : ℤ} {a : ℝ} {φ : Test (Fin n) ℝ} {x : Coord n} {p : P} {D D' : P → ℂ} {c : Class P}

theorem avoid_congr {E : P → ℝ} (h : c ∈ avoid E) (s : Supported E D) (s' : Supported E D') (e : ∀ p, z p = 0 → D p = D' p) : c * cls D = c * cls D' :=
  LivesOn.congr h s.tame s'.tame fun p q => (em (E p = 0)).elim (fun n => (s.eq_zero n).trans (s'.eq_zero n).symm) fun n => e p (q n)

theorem avoid_z {E : P → ℝ} (h : c ∈ avoid E) (s : Supported E D) : c * cls D * cls (z : P → ℝ) = 0 :=
  (LivesOn.mul_cls h D).mul_eq_zero fun _ q => q.1 (mt s.eq_zero q.2)

section

variable (U : Chart n N)

variable (P) in
abbrev timeOf (p : P) : ℝ := U.time (chain p)

def clamp (j : ℤ) : ℤ := if U.Adapted j then j else if j < U.index then U.index - 1 else U.index + 2

theorem adapted_clamp (j) : U.Adapted (clamp U j) := by unfold clamp; split_ifs <;> first | assumption | apply U.adapted <;> omega

variable (n) in
def unitFn : 𝓢(Euc (Fin n), ℝ) := (Chain.origin n).slice 0

@[simp] theorem unitFn_zero : unitFn n 0 = 1 := Chain.origin_zero

def halfAt (χ : AtomicBall n N → ℝ) (φ : Test (Fin n) ℝ) (p : P) : ℂ := half χ φ (chain p)

def cutOf (j : ℤ) (a : ℝ) : AtomicBall n N → ℝ := basicCut N U.height (clamp U j) a

def stepOf (j : ℤ) (a : ℝ) (B : AtomicBall n N) : ℝ := U.step j (j + 1) (B.move a)

def rise (j : ℤ) (x : Coord n) : ℝ := exactCut N (j + 1) 0 (U.datum.ball x) - exactCut N j 0 (U.datum.ball x)

def weightedExceptionalDivisor (j : ℤ) (W : AtomicBall n N → ℝ) (p : P) : ℂ := (U.E (fun x => rise U j x * W (U.datum.ball x)) (chain p) : ℝ)

def xFun (j : ℤ) (p : P) : ℝ := hodge (cutOf U j 0) (unitFn n) (chain p)

variable (P)

def aCls (j : ℤ) (a : ℝ) (φ : Test (Fin n) ℝ) : Class P := cls (halfAt (cutOf U j a) φ)
def xCls (j : ℤ) : Class P := cls (xFun U j)

end

section

variable {U : Chart n N} {U' : Chart n N'}

theorem clamp_eq (h : U.Adapted j) : clamp U j = j := ite_eq_left h

theorem stepAt_clamp (h : x ∈ U.box) (j) : stepAt (clamp U j) (U.datum.ball x).density = stepAt j (U.datum.ball x).density := by
  unfold clamp
  split_ifs with A l
  · rfl
  · rw [Chart.stepAt_eq_zero h (by omega), Chart.stepAt_eq_zero h l]
  · rw [Chart.stepAt_eq_one h le_rfl, Chart.stepAt_eq_one h (not_lt.1 fun _ => A (U.adapted (by omega) (by omega)))]

theorem adapted_of_rise (h : x ∈ U.box) (z : rise U j x ≠ 0) : U.Adapted j ∧ U.Adapted (j + 1) := by
  simp only [rise, exactCut_zero, sub_ne_zero] at z
  have a : U.index ≤ j + 1 := not_lt.1 fun _ => z (by rw [Chart.stepAt_eq_zero h (by omega), Chart.stepAt_eq_zero h (by omega)])
  have b : j ≤ U.index + 1 := not_lt.1 fun _ => z (by rw [Chart.stepAt_eq_one h (by omega), Chart.stepAt_eq_one h (by omega)])
  constructor <;> apply U.adapted <;> omega

theorem clamp_sheet (s : U'.IsSheet U) (j) : clamp U' j = clamp U j := by
  have : U'.Adapted j ↔ U.Adapted j := ⟨fun h => ⟨s.density ▸ h.1, s.density ▸ h.2⟩, s.adapted⟩
  simp only [clamp, this, s.index]

theorem stepOf_eq (U : Chart n N) (j a B) : stepOf U j a B = U.ω (B.move a) * (exactCut N (clamp U (j + 1)) a B - exactCut N (clamp U j) a B) := by
  by_cases h : U.ω (B.move a) = 0
  · simp [stepOf, Chart.step, h]
  obtain ⟨x, p, e, z⟩ := Datum.exists_of_sum_ne h
  simp [stepOf, Chart.step, exactCut, e, stepAt_clamp (U.box.mem_of_ne p.1 z)]

theorem halfAt_step (U : Chart n N) (j φ) : halfAt (P := P) (stepOf U j 0) φ = weightedExceptionalDivisor U j (·.mass φ) := funext fun p => congrArg Complex.ofReal <|
  ((U.E_ball (fun B => (exactCut N (j + 1) 0 B - exactCut N j 0 B) * B.mass φ) _).trans (by simp [half, stepOf, Chart.step, mul_assoc])).symm

theorem eAt_one (U : Chart n N) (j) (p : P) : weightedExceptionalDivisor U j 1 p = Zero.jump U j p := by simp [weightedExceptionalDivisor, Zero.jump, rise]

theorem eAt_sharp [NeZero n] (U : Chart n N) (j W) (s : z p = 0) : weightedExceptionalDivisor U j W p = sharpBallLabel U W p * weightedExceptionalDivisor U j 1 p := by
  by_cases m : chain p ∈ U.patch
  · simp only [weightedExceptionalDivisor, sharpBallLabel_eq ⟨m, s⟩, U.E_sharp s fun _ => _ * _, Chart.ball, Chart.point]; simp; ring
  · simp [weightedExceptionalDivisor, U.E_of_notMem m]

theorem inReach_clamp (U : Chart n N) (j) (h : Real.exp (2 * |a|) ≤ N.size) : InReach n N U.height (clamp U j) a :=
  ⟨((adapted_clamp U j).inReach le_rfl).1, h.trans size_le_reach⟩

theorem small_zero : Real.exp (2 * |0|) ≤ N.size := by simpa using NeZero.one_le

theorem small_log [NeZero M] (h : d ∣ M) : Real.exp (2 * |Real.log d|) ≤ (Window.sym M).size := by
  rw [abs_of_nonneg (Real.log_natCast_nonneg d), two_mul, Real.exp_add, Real.exp_log (Nat.cast_pos.2 (Nat.pos_of_dvd_of_pos h (NeZero.pos M))), ← sq]
  exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_dvd (NeZero.pos M) h) 2

theorem halfAt_cut (m : chain p ∈ U.patch) (h : Real.exp (2 * |a|) ≤ N.size) (j φ) : halfAt (cutOf U j a) φ p = half (exactCut N (clamp U j) a) φ (chain p) :=
  congrArg _ ((inReach_clamp U j h).half_eq (Chart.mem_reach m le_rfl) φ)

theorem xFun_eq (m : chain p ∈ U.patch) (j) : xFun U j p = hodge (exactCut N (clamp U j) 0) (unitFn n) (chain p) :=
  (inReach_clamp U j small_zero).hodge_eq (Chart.mem_reach m le_rfl) _

theorem xFun_sharp (h : U.IsSharp (chain p)) (j) : xFun U j p = U.cutTime (clamp U j) (chain p) := by
  rw [xFun_eq h.mem, h.hodge_eq (adapted_clamp U j), unitFn_zero, one_mul]

theorem z_pos (h : z p ≠ 0) : 0 < (chain p).z := (chain p).z_nonneg.lt_of_ne' h

theorem xFun_sheet (s : U'.IsSheet U) (m : chain p ∈ U'.patch) (h : z p ≠ 0) (j) : xFun U' j p = xFun U j p := by
  rw [xFun_eq m, xFun_eq (s.patch_subset m), clamp_sheet s, hodge_level (z_pos h)]

theorem supports_base (s : U'.IsSheet U) (h : U'.Supports D) : U.Supports D := supported_mono h (fun _ => U'.time_nonneg _) fun _ => s.time_le _

theorem mul_congr_patch {w w' : P → ℂ} (h : U.Supports D) (e : ∀ p, chain p ∈ U.patch → w p = w' p) : w * D = w' * D := funext fun p => by
  by_cases t : U.time (chain p) = 0
  · simp [h.eq_zero t]
  · simp [e p (U.mem_patch t)]

theorem Slant.relabel {w w' : P → ℂ} {u x : Class P} (h : Slant (timeOf P U) w u x) (e : ∀ p, chain p ∈ U.patch → w p = w' p) : Slant (timeOf P U) w' u x :=
  ⟨fun _ s => mul_congr_patch s e ▸ h.acts s, fun l s a => mul_congr_patch s e ▸ h.eq l s a⟩

theorem slant_of {w u : P → ℂ} (l : U.IsLabel w) (t : Tame u) (tx : Tame (xFun (P := P) U j)) (h : U.IsTrivial fun p => u p - w p * xFun U j p) :
    Slant (timeOf P U) w (cls u) (xCls P U j) :=
  ⟨fun _ => l.mul, fun c s a => (Chart.slope c s a l t tx.ofReal h).trans (by rw [cls_ofReal]; rfl)⟩

end

section

variable {R a : ι → ℝ} {N : ι → Window} {U : ∀ i, Chart n (N i)} (h : Chart.IsBounded R U) (j : ι → ℤ)
include h

theorem bounded_clamp : Bounded R fun i => (11 / 10 : ℝ) ^ (clamp (U i) (j i)).natAbs := h.adapted fun _ => adapted_clamp _ _

theorem basic_cut (b : Bounded R fun i => Real.exp (2 * |a i|)) : Basic R N fun i => cutOf (U i) (j i) (a i) :=
  basic_basicCut h.size h.height (bounded_clamp h j) b

theorem exceptional_stepOf (b : Bounded R fun i => Real.exp (2 * |a i|)) : Exceptional R N fun i => stepOf (U i) (j i) (a i) :=
  (((h.exceptional_move b).mul_exactCut (bounded_clamp h (j · + 1)) b).sub ((h.exceptional_move b).mul_exactCut (bounded_clamp h j) b)).congr
    fun i B => by rw [stepOf_eq, mul_sub]

theorem smooth_rise : Smooth R (fun i => (U i).box) fun i => rise (U i) (j i) :=
  have s (j) := smooth_exactCut (a := fun _ => 0) h.size h.height (bounded_clamp h j) (.const _) fun i => (U i).datum
  ((s (j · + 1)).sub (s j)).congr fun i x m => by simp [rise, stepAt_clamp m]

theorem bounded_xFun : BoundedTame R fun i => xFun (P := P) (U i) (j i) := (basic_cut (a := fun _ => 0) h j (.const _)).bounded_hodge P fun _ => .const _

omit h in
theorem norm_eAt_le {N : Window} (U : Chart n N) (j) {W : AtomicBall n N → ℝ} {C : ℝ} (l : ∀ x ∈ U.box, |W (U.datum.ball x)| ≤ C) (p : P) :
    ‖weightedExceptionalDivisor U j W p‖ ≤ C * U.time (chain p) := (Complex.norm_real _).trans_le <| U.norm_E_le fun _ x m => (norm_mul_le_of_le
  (abs_sub_le_of_nonneg_of_le (exactCut_nonneg ..) (exactCut_le_one ..) (exactCut_nonneg ..) (exactCut_le_one ..)) (l x m.mem)).trans_eq (one_mul C)

theorem bounded_jump : BoundedSupported R (fun i => timeOf P (U i)) fun i => weightedExceptionalDivisor (U i) (j i) 1 :=
  ⟨(h.tame_E P ((smooth_rise h j).mul (.const (.const 1)))).ofReal, _, .const (1 : ℝ), fun _ => norm_eAt_le _ _ (by simp)⟩

end

theorem linearAt_halfAt [NeZero M] {χ : AtomicBall n (.sym M) → ℝ} (h : Basic id (fun _ => .sym M) fun _ => χ) :
    ∃ k C, LinearAt (fun φ => cls (halfAt (P := P) χ φ)) M k C := by
  obtain ⟨r, _, -, lin⟩ := linearAt_cls P
  obtain ⟨l, C, -, t⟩ := h.tameLE_half P r
  simp only [show ∀ φ, cls (halfAt (P := P) χ φ) = _ from fun _ => cls_ofReal _]
  exact ⟨l, _, lin (abs_nonneg (C 0)) (fun _ _ u v p => half_add (fits_sym u) (fits_sym v) (h.converges_half 0 p (fits_sym u)) (h.converges_half 0 p (fits_sym v)))
    (fun _ _ _ _ => half_smul ..) fun φ u => ⟨(h.bounded_half P (fun _ => fits_sym u) fun _ => .const _).tame 0,
      (t 0 φ (fits_sym u)).mono (mul_le_mul_of_nonneg_right (le_abs_self _) (φ.seminorm_nonneg l))⟩⟩

theorem basic_cutOf (U : Chart n N) (j a) : Basic id (fun _ => N) fun _ => cutOf U j a := basic_cut U.isBounded _ (.const _)
theorem basic_stepOf (U : Chart n N) (j a) : Basic id (fun _ => N) fun _ => stepOf U j a := (exceptional_stepOf U.isBounded _ (.const _)).basic

theorem tame_halfAt {χ : AtomicBall n N → ℝ} (h : Basic id (fun _ => N) fun _ => χ) (f : N.Fits φ) : Tame (halfAt (P := P) χ φ) :=
  ((h.bounded_half P (fun _ => f) fun _ => .const _).tame 0).ofReal

theorem tame_xFun (U : Chart n N) (j) : Tame (xFun (P := P) U j) := (bounded_xFun (R := id) U.isBounded fun _ => j).tame 0
theorem supports_jump (U : Chart n N) (j) : U.Supports (weightedExceptionalDivisor (P := P) U j 1) := (bounded_jump (R := id) U.isBounded fun _ => j).supported 0

variable (n) in
theorem exists_mass_le : ∃ (C l : ℕ) (A : ℝ), ∀ {N} (U : Chart n N) (φ : Test (Fin n) ℝ), ∀ x ∈ U.box,
    |(U.datum.ball x).mass φ| ≤ big (max (2 * U.height) N.size) ^ C * (A * φ.seminorm l) := by
  obtain ⟨C, sum⟩ := exists_sum_le n
  obtain ⟨l, A, p, le⟩ := exists_m_le n (n + 2)
  refine ⟨C, l, A, fun {N} U φ x m => ?_⟩
  rw [Datum.ball, AtomicBall.mass_ball]
  refine (sum (f := U.datum.frame x) (((U.datum.shapeLE_ball (Box.proper m)).2 ⟨1, by simpa using (Box.heightLE m).toShapeLE⟩).spaced.mono (le_max_left _ _))
    (le_max_right _ _) fun t => (le _ _ (K := φ.seminorm l) fun u => ?_).trans (mul_le_of_le_one_right (mul_nonneg p.le (φ.seminorm_nonneg l)) (bellMass_le_one _))).2
  simpa only [𝔸.real_vec] using! φ.le_seminorm l (𝔸.vec u (N.lift ((U.datum.frame x).addr t).2))

theorem supports_mass (U : Chart n N) (j) (f : N.Fits φ) : U.Supports (weightedExceptionalDivisor (P := P) U j (·.mass φ)) :=
  ⟨halfAt_step (P := P) U j φ ▸ tame_halfAt (basic_stepOf U j 0) f, let ⟨_, _, _, l⟩ := exists_mass_le n; ⟨_, norm_eAt_le U j (l U φ)⟩⟩

variable [NeZero n] [NeZero M] [NeZero M'] {U : Chart n (.sym M)} {U' : Chart n (.sym M')}

theorem slant_half (U : Chart n (.sym M)) (j) (l : φ.level ∣ M) : Slant (timeOf P U) (slopeOf U φ) (aCls P U j 0 φ) (xCls P U j) :=
  slant_of (isLabel_slope U φ) (tame_halfAt (basic_cutOf U j 0) (fits_sym l)) (tame_xFun U j) <|
    (Chart.isTrivial_half (adapted_clamp U j) 0 (fits_sym l)).congr fun p s => by rw [halfAt_cut s.mem small_zero, slopeOf, sharpBallLabel_eq s, xFun_sharp s]; rfl

theorem xCls_sheet (s : U'.IsSheet U) (j) : xCls P U' j - xCls P U j ∈ avoid (timeOf P U') := by
  rw [xCls, xCls, ← cls_sub (tame_xFun U' j) (tame_xFun U j)]
  exact cls_mem_avoid fun p t h => sub_eq_zero.2 (xFun_sheet s (U'.mem_patch t) h j)

theorem shift_x (s : U'.IsSheet U) (j) : Shift (timeOf P U') 1 (xCls P U j) (xCls P U j) (xCls P U' j) (xCls P U' j) := ⟨.one, xCls_sheet s j, by simp⟩

theorem shift_of (s : U'.IsSheet U) {w w' u u' : P → ℂ} (h : Slant (timeOf P U) w (cls u) (xCls P U j)) (l : U'.IsLabel w') (t : Tame u) (t' : Tame u')
    (e : ∀ p, chain p ∈ U'.patch → w' p = w p) (d : ∀ p, chain p ∈ U'.patch → u' p - u p = w' p * (xFun U' j p - xFun U j p)) :
    Shift (timeOf P U') w (cls u) (xCls P U j) (cls u') (xCls P U' j) := by
  refine ⟨⟨fun _ h => mul_congr_patch h e ▸ l.mul h, fun c k => h.eq c (supports_base s k)⟩, xCls_sheet s j, fun k => ?_⟩
  rw [← mul_congr_patch k e, ← cls_sub t' t, xCls, xCls, ← cls_sub (tame_xFun U' j) (tame_xFun U j), ← cls_ofReal]
  exact Chart.slope_of_avoids k l (t'.sub t) ((tame_xFun U' j).sub (tame_xFun U j)).ofReal
    (fun p t q => by_contra fun h => q (by simp [xFun_sheet s (U'.mem_patch t) h])) fun p t => by simpa using d p (U'.mem_patch t)

theorem shift_half (s : U'.IsSheet U) (j) (l : φ.level ∣ M) :
    Shift (timeOf P U') (slopeOf U φ) (aCls P U j 0 φ) (xCls P U j) (aCls P U' j 0 φ) (xCls P U' j) := by
  refine shift_of s (slant_half U j l) (isLabel_slope U' φ) (tame_halfAt (basic_cutOf U j 0) (fits_sym l))
    (tame_halfAt (basic_cutOf U' j 0) (fits_sym (l.trans s.divides.den))) (fun p => slope_sheet s l) fun p m => ?_
  rw [halfAt_cut m small_zero, halfAt_cut (s.patch_subset m) small_zero, xFun_eq m, xFun_eq (s.patch_subset m), clamp_sheet s]
  simpa [sharpBallLabel, apply_ite Complex.ofReal] using congrArg Complex.ofReal (half_sheet (θ := if Zero.HasSharp U'.box then (U'.ball (chain p)).mass φ else 0)
    s (adapted_clamp U j) m (fits_sym l) (fun h => ite_eq_left (hasSharp_of h)) unitFn_zero 0)

theorem move_half (cl : U.datum.Clean) (j) (dv : d ∣ M) (l : φ.level ∣ M) (l' : (shrink d φ).level ∣ M) (s : U.Supports D) :
    cls D * aCls P U j (Real.log d) (shrink d φ) = cls D * aCls P U j 0 φ - cls (slopeOf U φ * D) * (Real.log d : ℂ) • cls (z : P → ℝ) := by
  have t := tame_halfAt (P := P) (basic_cutOf U j 0) (fits_sym l)
  have t' := tame_halfAt (P := P) (basic_cutOf U j (Real.log d)) (fits_sym l')
  have u : Tame fun p : P => (φ 0 : ℂ) * (chain p).anomaly d := (tame_G _).ofReal.mul _
  have := Chart.slope_of_avoids s (isLabel_slope U φ) ((t.sub t').add u) (isConvex_fibreWeight d).tame.ofReal
    (fun p _ h => (mul_eq_zero.1 ((chain p).z_mul_fibreWeight d)).resolve_right (mod_cast h)) fun p m => by
      replace m := U.mem_patch m
      rw [halfAt_cut m small_zero, halfAt_cut m (small_log dv), half_moved (θ := if Zero.HasSharp U.box then (U.ball (chain p)).mass φ else 0) cl
        (adapted_clamp U j) m dv (fits_sym l) (fits_sym l') fun h => ite_eq_left (hasSharp_of h), slopeOf, sharpBallLabel]
      split_ifs <;> push_cast <;> ring
  rw [cls_add (t.sub t') u, cls_sub t t', cls_const_mul, cls_ofReal, cls_ofReal, cls_unit (anomaly_mem_units _), smul_zero,
    class_fibreWeight (ne_zero_of_dvd_ne_zero (NeZero.ne M) dv)] at this
  rw [aCls, aCls, Pi.mul_def]
  linear_combination -this

theorem half_unclean (cl : ¬U.datum.Clean) (j) (h : Real.exp (2 * |a|) ≤ (Window.sym M).size) (l : φ.level ∣ M) (s : U.Supports D) :
    cls D * aCls P U j a φ = cls D * aCls P U j 0 φ :=
  cls_mul_congr (tame_halfAt (basic_cutOf U j a) (fits_sym l)) (tame_halfAt (basic_cutOf U j 0) (fits_sym l)) fun p q => by
    have m := U.mem_patch (mt s.eq_zero q)
    have k : U.IsSharp (chain p) := ⟨m, by_contra fun h => cl (Chart.clean_of_pos m (z_pos h))⟩
    rw [halfAt_cut m h, halfAt_cut m small_zero, k.half_eq (adapted_clamp U j) _ (fits_sym l), k.half_eq (adapted_clamp U j) _ (fits_sym l)]

theorem stepOf_origin (U : Chart n N) (j a) : stepOf U j a 0 = 0 := mul_eq_zero_of_left (U.datum.sum_of_rank _ (by simpa using (NeZero.ne n).symm)) _

theorem step_unclean (cl : ¬U.datum.Clean) (j a φ) : halfAt (P := P) (stepOf U j a) φ = halfAt (stepOf U j 0) φ :=
  funext fun p => congrArg Complex.ofReal <| total_congr (by simp [stepOf_origin]) fun t _ => by
    by_cases h : (chain p).z = 0
    · simp [stepOf, move_ball_eq, h]
    have (t : ℝ) : U.ω ((chain p).ball _ t) = 0 := by_contra fun q =>
      (Chart.exists_meets (mem_times_of_pos (z_pos h) _ t) q).elim fun _ m => cl (m.clean (z_pos h))
    simp [stepOf, Chart.step, move_ball_eq, this]

theorem move_step (U : Chart n (.sym M)) (j) (ne : d ≠ 0) (l : φ.level ∣ M) (l' : (shrink d φ).level ∣ M) (e : slopeOf (P := P) U (shrink d φ) = slopeOf U φ) :
    halfAt (P := P) (stepOf U j (Real.log d)) (shrink d φ) = halfAt (stepOf U j 0) φ := funext fun p => congrArg Complex.ofReal <| by
  by_cases h : (chain p).z = 0
  · have : halfAt (stepOf U j 0) (shrink d φ) p = halfAt (stepOf U j 0) φ p := by
      rw [halfAt_step, halfAt_step, eAt_sharp U j (·.mass _) h, eAt_sharp U j (·.mass _) h]; exact congr($e p * _)
    exact (total_congr (by simp [stepOf_origin]) fun t _ => by simp [stepOf, move_ball_eq, h]).trans (Complex.ofReal_injective this)
  have s := z_pos h
  obtain ⟨_, b, k⟩ := (chain p).exists_isBlurred s
  rw [half, half, total_eq (by simp [stepOf_origin]), total_eq (by simp [stepOf_origin]), (chain p).times_of_z_pos _ s, Measure.restrict_univ]
  refine Eq.trans (congrArg _ (funext fun t => ?_)) (integral_add_right_eq_self _ ((chain p).z * Real.log d))
  rw [← (chain p).mass_eq_ball _ (mem_times_of_pos s _ _) (fits_sym l), ← (chain p).mass_eq_ball _ (mem_times_of_pos s _ _) (fits_sym l')]
  have := (chain p).mass_mul M ne (t + (chain p).z * Real.log d) φ
  rw [(chain p).anomaly_nat ne, (mul_eq_zero.1 ((chain p).z_mul_fibreWeight d)).resolve_left h, zero_sub, add_neg_cancel_right] at this
  rw [← this]
  simp [stepOf, move_ball_eq, Chain.mass_apply, k.measure_eq]

theorem parts_eAt (dv : M ∣ M') (j) {W : AtomicBall n (.sym M) → ℝ} {W' : AtomicBall n (.sym M') → ℝ} (s : U.Supports (weightedExceptionalDivisor (P := P) U j W))
    (s' : ∀ U' : Chart n (.sym M'), U'.Supports (weightedExceptionalDivisor (P := P) U' j W')) 
    (e : ∀ {U' : Chart n (.sym M')} {c t x}, U'.IsSheet U → 0 < c.z → U'.Meets c t x → W' (U'.datum.ball x) = W (U.datum.ball x)) :
    Parts (timeOf P U) (weightedExceptionalDivisor U j W) (U.sheets (.sym M')) (timeOf P) (weightedExceptionalDivisor · j W') := by
  refine ⟨s, fun _ _ => s' _, fun _ m => supports_base (Chart.mem_sheets.1 m) (s' _), fun p h => ?_⟩
  rw [weightedExceptionalDivisor, ← Chart.sum_sheets (divides_sym dv) (z_pos h), Finset.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun U' k => congrArg _ (U'.E_congr fun t x m _ => ?_)
  rw [Chart.mem_sheets] at k
  simp [rise, k.density_ball, e k (z_pos h) m]

theorem parts_jump (dv : M ∣ M') (U : Chart n (.sym M)) (j) : Parts (timeOf P U) (weightedExceptionalDivisor U j 1) (U.sheets (.sym M')) (timeOf P) (weightedExceptionalDivisor · j 1) :=
  parts_eAt dv j (supports_jump U j) (supports_jump · j) fun _ _ _ => rfl

theorem parts_mass (dv : M ∣ M') (U : Chart n (.sym M)) (j) (l : φ.level ∣ M) :
    Parts (timeOf P U) (weightedExceptionalDivisor U j (·.mass φ)) (U.sheets (.sym M')) (timeOf P) fun U' => weightedExceptionalDivisor U' j (·.mass φ) :=
  parts_eAt dv j (supports_mass U j (fits_sym l)) (supports_mass · j (fits_sym (l.trans dv))) fun {_ c _ _} h s m => by
    obtain ⟨_, b, k⟩ := c.exists_isBlurred s
    rw [← m.ball, ← (h.meets m).ball, k.ball_eq, k.ball_eq, BlurredBall.mass_frame _ (fits_sym l), BlurredBall.mass_frame _ (fits_sym (l.trans dv))]

def truncateDivisorAt (U : Chart n N) (C : NNReal) (D : P → ℝ) (p : P) : ℂ := clip (C * U.time (chain p)) (D p)

theorem norm_truncateDivisorAt_le (U : Chart n N) (C D) (p : P) : ‖truncateDivisorAt U C D p‖ ≤ C * U.time (chain p) := (Complex.norm_real _).trans_le <|
  abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self (mul_nonneg C.2 (U.time_nonneg _))) (min_le_right _ _)⟩

theorem supports_truncateDivisorAt (U : Chart n N) (C) {D : P → ℝ} (t : Tame D) : U.Supports (truncateDivisorAt U C D) :=
  ⟨(((U.tame_time P).mul _).clip t).ofReal, C, norm_truncateDivisorAt_le U C D⟩

theorem parts_truncateDivisorAt (dv : M ∣ M') (U : Chart n (.sym M)) (C) {D : P → ℝ} (t : Tame D) :
    Parts (timeOf P U) (truncateDivisorAt U C D) (U.sheets (.sym M')) (timeOf P) (truncateDivisorAt · C D) := by
  refine ⟨supports_truncateDivisorAt U C t, fun _ _ => supports_truncateDivisorAt _ C t, fun _ m => supports_base (Chart.mem_sheets.1 m) (supports_truncateDivisorAt _ C t), fun p h => ?_⟩
  have off {N} {U : Chart n N} (m : chain p ∉ U.patch) : truncateDivisorAt U C D p = 0 := (supports_truncateDivisorAt U C t).eq_zero (U.E_of_notMem m _)
  rw [Finset.sum_apply]
  by_cases m : chain p ∈ U.patch
  · obtain ⟨U', s, m⟩ := Chart.exists_sheet (divides_sym dv) m (z_pos h)
    rw [Finset.sum_eq_single_of_mem U' (Chart.mem_sheets.2 s) fun V k ne => off fun q => ne ((Chart.mem_sheets.1 k).unique s (z_pos h) q m),
      truncateDivisorAt, truncateDivisorAt, Chart.time, Chart.time, s.E_eq m (z_pos h)]
  · rw [off m, Finset.sum_eq_zero fun V k => off fun q => m ((Chart.mem_sheets.1 k).patch_subset q)]

end Grand.Series
