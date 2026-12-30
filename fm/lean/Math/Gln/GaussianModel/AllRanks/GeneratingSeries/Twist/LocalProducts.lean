import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.SlopeLabels
import Gln.GaussianModel.AllRanks.GeneratingSeries.LocalPolynomials

noncomputable section

namespace Grand.Series.Twist
open Limit Tube Label Ample Finset

variable {n k M M' : ℕ} [HasField n] {P : Type} [Setting n P] [NeZero n] [NeZero M] [NeZero M'] {U : Chart n (.sym M)} {V : Chart n (.sym M')} {j : ℤ}

variable (P) in
def xTwist (a : FinIdele n) (U : Chart n (.sym M)) (j : ℤ) : Class P := xCls P U j - cls fun p : P => (twister a).fibre (chain p)

variable (P) in
structure IsCut (a : FinIdele n) (U : Chart n (.sym M)) (j : ℤ) (W : AtomicBall n (.sym M') → ℝ) : Prop where
  basic : Basic id (fun _ => .sym M') fun _ => W
  adapted : U.Adapted j
  twists : ∀ p : P, chain p ∈ U.patch → (twister a).Twists W (exactCut (.sym M) j 0) (chain p)

section
variable {a : FinIdele n} {φ : Test (Fin n) ℝ} {W : AtomicBall n (.sym M') → ℝ} (d : fieldLevel n ∣ M) (l : φ.level ∣ M) (h : (twister a).High M M')
include d l h

theorem IsCut.slant (w : IsCut P a U j W) : Slant (timeOf P U) (label a U φ) (cls (halfAt W ((twister a).A⁻¹ • φ))) (xTwist P a U j) := by
  have t := (tame_xFun (P := P) U j).sub (tame_fibre a)
  refine ⟨acts_of (isLabel_label a U φ), fun c s v => (Chart.slope c s v (isLabel_label a U φ) (tame_halfAt w.basic (fits_sym (h.level l)))
    (t.sub (tame_G ((twister a).A⁻¹ • Chain.origin n))).ofReal ?_).trans ?_⟩
  · refine (Chart.isTrivial_ofReal.2 (((twister a).trivialOn_rest U d l P).add
      ((Trivial.of_unit (G_mem_units ((twister a).A⁻¹ • Chain.origin n))).mul (.const (φ 0))))).congr fun p s => ?_
    rw [halfAt, (w.twists p s.mem).half_sharp d l h (isFixed p) s w.adapted, label_sharp d l s, xFun_sharp s, clamp_eq w.adapted, Twister.lag]
    simp only [RCLike.ofReal_eq_complex_ofReal]; push_cast; ring
  · rw [cls_ofReal, cls_sub t (tame_G _), cls_G, sub_zero, cls_sub (tame_xFun U j) (tame_fibre a)]; rfl

theorem IsCut.shift (w : IsCut P a U j W) (s : V.IsSheet U) : Shift (timeOf P V) (label a U φ) (cls (halfAt W ((twister a).A⁻¹ • φ))) (xTwist P a U j)
    (aCls P V j 0 ((twister a).A⁻¹ • φ)) (xCls P V j) := by
  have t := (tame_xFun (P := P) U j).sub (tame_fibre a)
  have u := tame_halfAt (P := P) w.basic (fits_sym (h.level l))
  have v := tame_halfAt (P := P) (basic_cutOf V j 0) (fits_sym (h.level l))
  have e : xCls P V j - xTwist P a U j = cls fun p : P => xFun V j p - (xFun U j p - (twister a).fibre (chain p)) := by
    rw [cls_sub (tame_xFun V j) t, cls_sub (tame_xFun U j) (tame_fibre a)]; rfl
  have zero (p : P) (m : timeOf P V p ≠ 0) (o : z p ≠ 0) : xFun V j p - (xFun U j p - (twister a).fibre (chain p)) = 0 := by
    rw [xFun_sheet s (V.mem_patch m) o, Twister.fibre_blurred _ (z_pos o), sub_zero, sub_self]
  refine ⟨⟨fun _ k => mul_congr_patch k (fun p => label_sheet d l h s) ▸ (isLabel_slope V _).mul k, fun c k => (w.slant d l h).eq c (supports_base s k)⟩,
    e ▸ cls_mem_avoid zero, fun k => ?_⟩
  rw [← mul_congr_patch k fun p => label_sheet d l h s, aCls, ← cls_sub v u, e, ← cls_ofReal]
  refine Chart.slope_of_avoids k (isLabel_slope V _) (v.sub u) ((tame_xFun V j).sub t).ofReal (fun p m q => by_contra fun o => q (by simp [zero p m o])) fun p m => ?_
  have mem := V.mem_patch m
  rw [halfAt_cut mem small_zero, clamp_eq (s.adapted w.adapted), halfAt]
  by_cases o : z p = 0
  · rw [← Complex.ofReal_sub, ((w.twists p (s.patch_subset mem)).half_sheet d l h (isFixed p) s ⟨mem, o⟩ w.adapted).2, label_sheet d l h s mem,
      label_sharp d l (s.isSharp ⟨mem, o⟩), xFun_sharp ⟨mem, o⟩, xFun_sharp (s.isSharp ⟨mem, o⟩), clamp_sheet s, clamp_eq w.adapted]
    simp
  · simp [zero p m o, (w.twists p (s.patch_subset mem)).half_blurred (z_pos o)]

variable (w : ∀ p : P, (twister a).Twists W (U.step j (j + 1)) (chain p))
include w

theorem step_sharp (p : P) (o : z p = 0) : halfAt W ((twister a).A⁻¹ • φ) p = label a U φ p * weightedExceptionalDivisor U j 1 p := by
  by_cases m : chain p ∈ U.patch
  · rw [halfAt, (w p).step_sharp d l h (isFixed p) ⟨m, o⟩, label_sharp d l ⟨m, o⟩]; simp [weightedExceptionalDivisor, rise]
  · simp [halfAt, (w p).step_away (isFixed p) m, weightedExceptionalDivisor, U.E_of_notMem m]

theorem parts_step (t : Tame (halfAt (P := P) W ((twister a).A⁻¹ • φ))) :
    Parts (timeOf P U) (halfAt W ((twister a).A⁻¹ • φ)) (U.sheets (.sym M')) (timeOf P) fun V => weightedExceptionalDivisor V j (·.mass ⇑((twister a).A⁻¹ • φ)) := by
  have part (V) := supports_mass (P := P) V j (fits_sym (h.level l))
  have inside (V) (m : V ∈ U.sheets _) := supports_base (Chart.mem_sheets.1 m) (part V)
  have sum (ψ) (p : P) (o : z p ≠ 0) : halfAt W ψ p = (∑ V ∈ U.sheets (.sym M'), weightedExceptionalDivisor V j (·.mass ψ)) p := by
    rw [Finset.sum_apply]
    by_cases m : chain p ∈ U.patch
    · obtain ⟨V, s, k⟩ := Chart.exists_sheet (divides_sym h.dvd) m (z_pos o)
      rw [sum_eq_single_of_mem V (Chart.mem_sheets.2 s) fun V' s' ne => by
        simp [weightedExceptionalDivisor, V'.E_of_notMem fun k' => ne ((Chart.mem_sheets.1 s').unique s (z_pos o) k' k)], ← halfAt_step, halfAt, (w p).step_blurred (z_pos o) s k]
      unfold stepOf; simp [halfAt]
    · rw [halfAt, (w p).step_away (isFixed p) m]
      exact (sum_eq_zero fun V s => by simp [weightedExceptionalDivisor, V.E_of_notMem fun k => m ((Chart.mem_sheets.1 s).patch_subset k)]).symm
  obtain ⟨A, u⟩ := (supported_sum inside).le
  obtain ⟨B, v⟩ := ((isLabel_label a U φ).mul (supports_jump (P := P) U j)).le
  refine ⟨⟨t, max A B, fun p => ?_⟩, fun V _ => part V, inside, sum _⟩
  rw [max_mul_of_nonneg _ _ (U.time_nonneg _)]
  by_cases o : z p = 0
  exacts [le_max_of_le_right (step_sharp d l h w p o ▸ v p), le_max_of_le_left (sum _ p o ▸ u p)]

end

variable {a : Fin k → FinIdele n} {φ : Fin k → Test (Fin n) ℝ} (d : fieldLevel n ∣ M) (l : ∀ c, (φ c).level ∣ M) (h : ∀ c, (twister (a c)).High M M')
include d l h

theorem labels_sheet (s : V.IsSheet U) {D : P → ℂ} (k : V.Supports D) : (∏ c, slopeOf V ((twister (a c)).A⁻¹ • φ c)) * D = (∏ c, label (a c) U (φ c)) * D :=
  mul_congr_patch k fun p m => by simp only [Finset.prod_apply, label_sheet d (l _) (h _) s m]

theorem parts_labels {D D'} (x : Parts (timeOf P U) D (U.sheets (.sym M')) (timeOf P) D') :
    Parts (timeOf P U) ((∏ c, label (a c) U (φ c)) * D) (U.sheets (.sym M')) (timeOf P) fun V => (∏ c, label (a c) U (φ c)) * D' V :=
  x.mul (Acts.prod fun _ _ => acts_of (isLabel_label ..)) fun V m _ k => labels_sheet d l h (Chart.mem_sheets.1 m) k ▸ acts_slopes V _ univ k

theorem level_of_twists_of_tame {S : Fin k → AtomicBall n (.sym M') → ℝ} {W : ℤ → Fin k → AtomicBall n (.sym M') → ℝ}
    (s : ∀ c (p : P), (twister (a c)).Twists (S c) (U.step j (j + 1)) (chain p)) (t : ∀ c, Tame (halfAt (P := P) (S c) ((twister (a c)).A⁻¹ • φ c)))
    (w : ∀ i c, IsCut P (a c) U (cutAt j i c) (W (cutAt j i c) c)) :
    ∑ V ∈ U.sheets (.sym M'), (singleStepPoly P V j 0 (fun c => (twister (a c)).A⁻¹ • φ c) - cls ((∏ c, label (a c) U (φ c)) * weightedExceptionalDivisor V j 1) * powers k P V j) =
      telescope j (fun c => cls (halfAt (S c) ((twister (a c)).A⁻¹ • φ c))) (fun j c => cls (halfAt (W j c) ((twister (a c)).A⁻¹ • φ c))) -
        cls ((∏ c, label (a c) U (φ c)) * weightedExceptionalDivisor U j 1) * telescope j 1 fun j c => xTwist P (a c) U j := by
  simp only [singleStepPoly_zero, powers, telescope, Pi.one_apply, one_mul, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => (parts_step d (l i) (h i) (s i) (t i)).level (parts_labels d l h (parts_jump (h i).dvd U j))
    (.prod fun c _ => (w i c).slant d (l c) (h c)) (fun V m => .prod fun c _ => (w i c).shift d (l c) (h c) (Chart.mem_sheets.1 m)) (fun p o => ?_) fun V m p o => ?_
  · rw [step_sharp d (l i) (h i) (s i) p o, ← prod_erase_mul univ _ (mem_univ i), ← mul_assoc]; rfl
  by_cases mem : chain p ∈ V.patch
  · simpa only [Pi.mul_apply, Finset.prod_apply, label_sheet d (l _) (h _) (Chart.mem_sheets.1 m) mem] using
      term_sharp V j (fun c => (twister (a c)).A⁻¹ • φ c) i p o
  · simp [weightedExceptionalDivisor, V.E_of_notMem mem]

theorem restricted_level (dv : M ∣ M') {W : Fin k → AtomicBall n (.sym M') → ℝ} (w : ∀ c, IsCut P (a c) U j (W c)) (C) {D : P → ℝ} (t : Tame D) :
    ∑ V ∈ U.sheets (.sym M'), (cls (truncateDivisorAt V C D) * ∏ c, aCls P V j 0 ((twister (a c)).A⁻¹ • φ c) - cls ((∏ c, label (a c) U (φ c)) * truncateDivisorAt V C D) * xCls P V j ^ k) =
      cls (truncateDivisorAt U C D) * ∏ c, cls (halfAt (W c) ((twister (a c)).A⁻¹ • φ c)) - cls ((∏ c, label (a c) U (φ c)) * truncateDivisorAt U C D) * ∏ c, xTwist P (a c) U j := by
  simpa only [Fin.prod_const] using (parts_truncateDivisorAt dv U C t).level (parts_labels d l h (parts_truncateDivisorAt dv U C t)) (.prod (s := univ) fun c _ => (w c).slant d (l c) (h c))
    (fun V m => .prod fun c _ => (w c).shift d (l c) (h c) (Chart.mem_sheets.1 m)) (fun _ _ => rfl) fun _ _ _ _ => rfl

end Grand.Series.Twist
