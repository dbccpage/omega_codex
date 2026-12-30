import Gln.GaussianModel.AllRanks.GeneratingSeries.LocalPolynomialFactors

noncomputable section

namespace Grand.Series

open Limit Tube Label Finset
open Chain (shrink)

variable {n k d M M' : ℕ} [HasField n] {P : Type} [Setting n P] {N : Window} {c : Class P} {w : P → ℂ}

variable (P) in
structure Kind (k : ℕ) where
  poly : ∀ {N}, Chart n N → (Fin (k + 1) → ℝ) → (Fin (k + 1) → Test (Fin n) ℝ) → Class P
  D : ∀ {N}, Chart n N → P → ℂ
  X : ∀ {N}, Chart n N → Class P
  Y : ∀ {N}, Chart n N → Class P
  multi : ∀ {M} [NeZero M] (U : Chart n (.sym M)) (a), Multi M (poly U a)
  parts : ∀ {M M'} [NeZero M] [NeZero M'], M ∣ M' → ∀ U : Chart n (.sym M), Parts (timeOf P U) (D U) (U.sheets (.sym M')) (timeOf P) D
  sheet : ∀ {M M'} [NeZero M] [NeZero M'] {U : Chart n (.sym M)} {U' : Chart n (.sym M')}, U'.IsSheet U → Y U' - Y U ∈ avoid (timeOf P U')
  kill : ∀ {M} [NeZero M] {U : Chart n (.sym M)} {c φ}, c ∈ avoid (timeOf P U) → (∀ i, (φ i).level ∣ M) →
    c * poly U 0 φ = c * (cls ((∏ i, slopeOf U (φ i)) * D U) * X U)
  level : ∀ {M M'} [NeZero M] [NeZero M'], M ∣ M' → ∀ (U : Chart n (.sym M)) {φ}, (∀ i, (φ i).level ∣ M) →
    ∑ U' ∈ U.sheets (.sym M'), (poly U' 0 φ - cls ((∏ i, slopeOf U (φ i)) * D U') * X U') = poly U 0 φ - cls ((∏ i, slopeOf U (φ i)) * D U) * X U
  unclean : ∀ {M} [NeZero M] {U : Chart n (.sym M)} {a φ}, ¬U.datum.Clean → (∀ i, Real.exp (2 * |a i|) ≤ (Window.sym M).size) → (∀ i, (φ i).level ∣ M) →
    poly U a φ = poly U 0 φ
  move : ∀ {M d : ℕ} [NeZero M] {U : Chart n (.sym M)} {φ : Fin k → Test (Fin n) ℝ} {ψ}, U.datum.Clean → d ∣ M → (∀ i, (φ i).level ∣ M) → ψ.level ∣ M →
    (shrink d ψ).level ∣ M → slopeOf (P := P) U (shrink d ψ) = slopeOf U ψ → poly U (Fin.snoc 0 (Real.log d)) (Fin.snoc φ (shrink d ψ)) =
      poly U 0 (Fin.snoc φ ψ) - (Real.log d : ℂ) • cls (z : P → ℝ) * (cls (slopeOf U ψ * ((∏ i, slopeOf U (φ i)) * D U)) * Y U)

variable (P) in
def singleStepPoly (U : Chart n N) (j : ℤ) (a : Fin k → ℝ) (φ : Fin k → Test (Fin n) ℝ) : Class P :=
  telescope j (fun i => cls (halfAt (stepOf U j (a i)) (φ i))) fun j i => aCls P U j (a i) (φ i)

variable (P k) in
def powers (U : Chart n N) (j : ℤ) : Class P := ∑ i : Fin k, ∏ i' ∈ univ.erase i, xCls P U (cutAt j i i')

theorem powers_eq (U : Chart n N) (j) : powers k P U j = ∑ i ∈ range k, xCls P U (j + 1) ^ i * xCls P U j ^ (k - 1 - i) := by
  rw [← telescope_const]; simp [powers, telescope]

theorem powers_succ (U : Chart n N) (j) : powers (k + 1) P U j = powers k P U j * xCls P U j + xCls P U (j + 1) ^ k := by
  rw [powers_eq, powers_eq, Nat.add_sub_cancel, geom_sum₂_succ_eq]; ring

theorem singleStepPoly_zero (U : Chart n N) (j) (φ : Fin k → Test (Fin n) ℝ) :
    singleStepPoly P U j 0 φ = ∑ i, cls (weightedExceptionalDivisor U j (·.mass (φ i))) * ∏ i' ∈ univ.erase i, aCls P U (cutAt j i i') 0 (φ i') := by
  simp only [singleStepPoly, telescope, Pi.zero_apply, halfAt_step]

theorem singleStepPoly_snoc (U : Chart n N) (j a b) (φ : Fin k → Test (Fin n) ℝ) (ψ) : singleStepPoly P U j (Fin.snoc a b) (Fin.snoc φ ψ) =
    singleStepPoly P U j a φ * aCls P U j b ψ + cls (halfAt (stepOf U j b) ψ) * ∏ i, aCls P U (j + 1) (a i) (φ i) := by simp [singleStepPoly, telescope_succ]

def stepPolyWeight (U : Chart n N) (j : ℤ) (a : Fin k → ℝ) (i i' : Fin k) : AtomicBall n N → ℝ :=
  if i' = i then stepOf U j (a i) else cutOf U (cutAt j i i') (a i')

theorem singleStepPoly_eq (U : Chart n N) (j a) (φ : Fin k → Test (Fin n) ℝ) : singleStepPoly P U j a φ = ∑ i, ∏ i', cls (halfAt (stepPolyWeight U j a i i') (φ i')) := by
  rw [singleStepPoly, telescope]
  refine sum_congr rfl fun i m => ?_
  rw [← mul_prod_erase univ _ m]
  exact congr($(by simp [stepPolyWeight]) * $(prod_congr rfl fun i' h => by simp [stepPolyWeight, ne_of_mem_erase h, aCls]))

theorem acts_of {U : Chart n N} (h : U.IsLabel w) : Acts (timeOf P U) w := fun _ => h.mul

variable [NeZero n] [NeZero M] [NeZero M'] {U : Chart n (.sym M)} {U' : Chart n (.sym M')} {φ : Fin k → Test (Fin n) ℝ}

theorem acts_slopes (U : Chart n (.sym M)) (φ : Fin k → Test (Fin n) ℝ) (s) : Acts (timeOf P U) (∏ i ∈ s, slopeOf U (φ i)) :=
  .prod fun _ _ => acts_of (isLabel_slope U _)

theorem term_sharp (U : Chart n N) (j) (φ : Fin k → Test (Fin n) ℝ) (i) (p : P) (s : z p = 0) :
    (∏ i' ∈ univ.erase i, slopeOf U (φ i')) p * weightedExceptionalDivisor U j (·.mass (φ i)) p = (∏ i, slopeOf U (φ i)) p * weightedExceptionalDivisor U j 1 p := by
  rw [eAt_sharp U j _ s, ← prod_erase_mul univ _ (mem_univ i), ← mul_assoc]; rfl

theorem term_kill (h : c ∈ avoid (timeOf P U)) (l : ∀ i, (φ i).level ∣ M) (a : Acts (timeOf P U) w) (j i) :
    c * cls (w * weightedExceptionalDivisor U j (·.mass (φ i))) * ∏ i' ∈ univ.erase i, aCls P U (cutAt j i i') 0 (φ i') =
      c * cls (w * ((∏ i, slopeOf U (φ i)) * weightedExceptionalDivisor U j 1)) * ∏ i' ∈ univ.erase i, xCls P U (cutAt j i i') := by
  have s := a (supports_mass U j (fits_sym (l i)))
  rw [(Slant.prod fun i' _ => slant_half U (cutAt j i i') (l i')).kill h s, avoid_congr h (acts_slopes U φ _ s) (a (acts_slopes U φ univ (supports_jump U j)))]
  exact fun p s => (mul_left_comm ..).trans congr(w p * $(term_sharp U j φ i p s))

theorem mul_stepPoly2_eq_of_mem_avoid (h : c ∈ avoid (timeOf P U)) (l : ∀ i, (φ i).level ∣ M) (j) :
    c * singleStepPoly P U j 0 φ = c * (cls ((∏ i, slopeOf U (φ i)) * weightedExceptionalDivisor U j 1) * powers k P U j) := by
  simp only [singleStepPoly_zero, powers, mul_sum, ← mul_assoc]
  exact sum_congr rfl fun i _ => by simpa only [one_mul] using term_kill h l .one j i

theorem powers_sheet (s : U'.IsSheet U) (k j) : powers k P U' j - powers k P U j ∈ avoid (timeOf P U') := by
  rw [powers, powers, ← sum_sub_distrib]
  exact sum_mem fun i _ => (Shift.prod fun i' _ => shift_x s _).mem

theorem slopes_sheet (s : U'.IsSheet U) (l : ∀ i, (φ i).level ∣ M) {D : P → ℂ} (h : U'.Supports D) :
    (∏ i, slopeOf U' (φ i)) * D = (∏ i, slopeOf U (φ i)) * D := mul_congr_patch h fun p m => by simp only [Finset.prod_apply, slope_sheet s (l _) m]

theorem parts_slopes (dv : M ∣ M') (U : Chart n (.sym M)) (l : ∀ i, (φ i).level ∣ M) {D D'} (h : Parts (timeOf P U) D (U.sheets (.sym M')) (timeOf P) D') :
    Parts (timeOf P U) ((∏ i, slopeOf U (φ i)) * D) (U.sheets (.sym M')) (timeOf P) fun U' => (∏ i, slopeOf U (φ i)) * D' U' :=
  h.mul (acts_slopes U φ univ) fun _ m => Acts.prod fun i _ => (shift_half (P := P) (Chart.mem_sheets.1 m) 0 (l i)).acts

theorem stepPoly_sub_cls_mul_powers_eq (dv : M ∣ M') (U : Chart n (.sym M)) (l : ∀ i, (φ i).level ∣ M) (j) :
    ∑ U' ∈ U.sheets (.sym M'), (singleStepPoly P U' j 0 φ - cls ((∏ i, slopeOf U (φ i)) * weightedExceptionalDivisor U' j 1) * powers k P U' j) =
      singleStepPoly P U j 0 φ - cls ((∏ i, slopeOf U (φ i)) * weightedExceptionalDivisor U j 1) * powers k P U j := by
  simp only [singleStepPoly_zero, powers, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have a := Slant.prod (s := univ.erase i) fun i' _ => slant_half (P := P) U (cutAt j i i') (l i')
  have b (U') (m : U' ∈ U.sheets (.sym M')) := Shift.prod (s := univ.erase i) fun i' _ => shift_half (P := P) (Chart.mem_sheets.1 m) (cutAt j i i') (l i')
  refine (parts_mass dv U j (l i)).level (parts_slopes dv U l (parts_jump dv U j)) a b (term_sharp U j φ i) fun U' m p s => ?_
  by_cases h : chain p ∈ U'.patch
  · simpa only [Pi.mul_apply, Finset.prod_apply, slope_sheet (Chart.mem_sheets.1 m) (l _) h] using term_sharp U' j φ i p s
  · simp [weightedExceptionalDivisor, U'.E_of_notMem h]

variable (P k) in
def weightedDivisorKind (j : ℤ) : Kind P k where
  poly U := singleStepPoly P U j
  D U := weightedExceptionalDivisor U j 1
  X U := powers (k + 1) P U j
  Y U := powers k P U j
  multi U a := by
    rw [funext (singleStepPoly_eq (P := P) U j a)]
    refine .sum fun i _ => .prod (L := fun i' φ => cls (halfAt (stepPolyWeight U j a i i') φ)) fun i' => linearAt_halfAt ?_
    unfold stepPolyWeight; split_ifs; exacts [basic_stepOf .., basic_cutOf ..]
  parts dv U := parts_jump dv U j
  sheet s := powers_sheet s k j
  kill h l := mul_stepPoly2_eq_of_mem_avoid h l j
  level dv U _ l := stepPoly_sub_cls_mul_powers_eq dv U l j
  unclean {M _ U a φ} cl h l := by
    unfold singleStepPoly telescope
    refine sum_congr rfl fun i _ => ?_
    simp only [step_unclean cl j (a i), Pi.zero_apply, halfAt_step]
    exact mul_prod_congr fun i' _ => half_unclean cl _ (h i') (l i') (supports_mass U j (fits_sym (l i)))
  move {M d _ U φ ψ} cl dv l m m' e := by
    rw [← Fin.snoc_init_self (0 : Fin (k + 1) → ℝ), singleStepPoly_snoc, singleStepPoly_snoc, move_step U j (ne_zero_of_dvd_ne_zero (NeZero.ne M) dv) m m' e, add_sub_right_comm]
    congr 1
    simp only [show Fin.init (0 : Fin (k + 1) → ℝ) = 0 from rfl, Pi.zero_apply, singleStepPoly_zero, powers, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    linear_combination (∏ i' ∈ univ.erase i, aCls P U (cutAt j i i') 0 (φ i')) * move_half cl j dv m m' (supports_mass (P := P) U j (fits_sym (l i))) -
      term_kill (c := (Real.log d : ℂ) • cls (z : P → ℝ)) (LivesOn.smul (z_mem_avoid _) _) l (acts_of (isLabel_slope U ψ)) j i

variable (k) in
def restricted (C : NNReal) {D : P → ℝ} (t : Tame D) (j : ℤ) : Kind P k where
  poly U a φ := cls (truncateDivisorAt U C D) * ∏ i, aCls P U j (a i) (φ i)
  D U := truncateDivisorAt U C D
  X U := xCls P U j ^ (k + 1)
  Y U := xCls P U j ^ k
  multi U a := (Multi.prod fun i => linearAt_halfAt (basic_cutOf U j (a i))).mul_left _
  parts dv U := parts_truncateDivisorAt dv U C t
  sheet s := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow ..) (xCls_sheet s j)
  kill {M _ U c φ} h l := by simpa [mul_assoc] using (Slant.prod (s := univ) fun i _ => slant_half U j (l i)).kill h (supports_truncateDivisorAt U C t)
  level {M M' _ _} dv U φ l := by
    have s (U') (m : U' ∈ U.sheets (.sym M')) := Shift.prod (s := univ) fun i _ => shift_half (P := P) (Chart.mem_sheets.1 m) j (l i)
    simpa only [Fin.prod_const, Pi.zero_apply] using (parts_truncateDivisorAt dv U C t).level (parts_slopes dv U l (parts_truncateDivisorAt dv U C t))
      (.prod fun i _ => slant_half U j (l i)) s (fun _ _ => rfl) fun _ _ _ _ => rfl
  unclean cl h l := mul_prod_congr fun i _ => half_unclean cl j (h i) (l i) (supports_truncateDivisorAt _ C t)
  move {M d _ U φ ψ} cl dv l m m' _ := by
    have := (Slant.prod (s := univ) fun i _ => slant_half U j (l i)).kill (c := (Real.log d : ℂ) • cls (z : P → ℝ)) (LivesOn.smul (z_mem_avoid _) _)
      (acts_of (isLabel_slope U ψ) (supports_truncateDivisorAt U C t))
    rw [Fin.prod_const, mul_left_comm _ (slopeOf U ψ)] at this
    simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.zero_apply]
    linear_combination (∏ i, aCls P U j 0 (φ i)) * move_half cl j dv m m' (supports_truncateDivisorAt U C t) - this

end Grand.Series
