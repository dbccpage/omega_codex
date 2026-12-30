import Gln.GaussianModel.FiniteCovers.Diffusion.LevyKhintchine.ApproximateIdentity

noncomputable section
namespace FiniteCoverTheory.Diffusion.Levy
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Set Filter Topology Metric
open GaussianFoundations.Zeros.Formula (half half_pos' continuous_half)
variable {Z : Flow} {β f g : Z → ℝ} {b : ℝ}

def square (f : Z → ℝ) : ℝ := ∫ z, f z ^ 2

def change (f : Z → ℝ) (x z : Z) : ℝ := f (z * x) - f z

def meanSquareTranslationDist (f : Z → ℝ) (x : Z) : ℝ := square (change f x)

theorem square_nonneg (f : Z → ℝ) : 0 ≤ square f := integral_nonneg fun _ => sq_nonneg _

theorem wobble_nonneg (f : Z → ℝ) (x) : 0 ≤ meanSquareTranslationDist f x := square_nonneg _

@[simp] theorem meanSquareTranslationDist_one : meanSquareTranslationDist f 1 = 0 := by simp [meanSquareTranslationDist, square, change]

theorem change_eq (x) : change f x = shift x⁻¹ f - f := by ext; simp [change, shift]

theorem square_shift (x) : square (shift x f) = square f := integral_mul_right_eq_self (f · ^ 2) _

theorem half_conv : half * conv β f = conv (half * β) (half * f) := by
  ext z
  simp only [Pi.mul_apply, Zeros.conv, ← integral_const_mul]
  exact congrArg _ (funext fun y => by have := half_pos' y; simp; field_simp)

theorem Within.mul (w : Within b f) (g) : Within b (g * f) := fun z n => w z (right_ne_zero_of_mul n)

theorem Within.integral_far (w : Within b f) {x} (l : 2 * b < |Z.pos x|) : ∫ z, f (z * x) * f z = 0 := by_contra fun n => by
  obtain ⟨z, n⟩ := exists_ne_zero_of_integral_ne_zero n
  have p := w _ (left_ne_zero_of_mul n)
  have q := w _ (right_ne_zero_of_mul n)
  rw [Z.pos_mul] at p
  grind

section
variable (a : IsBdd f) (c : IsBdd g) (x : Z)
include a

theorem bdd_half : IsBdd (half * f) := a.continuous_mul continuous_half

theorem bdd_change : IsBdd (change f x) := change_eq x ▸ (a.shift _).sub a

theorem integrable_sq : Integrable fun z => f z ^ 2 := by simpa only [sq] using! (a.mul a).integrable

theorem meanSquareTranslationDist_pow (k : ℕ) : meanSquareTranslationDist f (x ^ k) ≤ k ^ 2 * meanSquareTranslationDist f x := by
  have i (j : ℕ) (_ : j ∈ Finset.range k) := (integrable_sq (bdd_change a x)).comp_mul_right (x ^ j)
  refine (integral_mono (integrable_sq (bdd_change a _)) ((integrable_finsetSum _ i).const_mul (k : ℝ)) fun z => ?_).trans_eq ?_
  · have := sq_sum_le_card_mul_sum_sq (s := Finset.range k) (f := fun j => f (z * x ^ (j + 1)) - f (z * x ^ j))
    rw [Finset.sum_range_sub (fun j => f (z * x ^ j))] at this
    simpa [change, pow_succ x, mul_assoc] using this
  · rw [integral_const_mul, integral_finsetSum _ i]
    simp [integral_mul_right_eq_self (change f x · ^ 2), meanSquareTranslationDist, square]; ring

section
include c

theorem square_le {h : Z → ℝ} (p q : ℝ) (l : ∀ z, h z ^ 2 ≤ p * f z ^ 2 + q * g z ^ 2) : square h ≤ p * square f + q * square g := by
  have i := (integrable_sq a).const_mul p
  have j := (integrable_sq c).const_mul q
  refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg (h z)) (i.add j) (.of_forall l)).trans_eq ?_
  rw [integral_add' i j, integral_const_mul, integral_const_mul]; rfl

theorem square_sub : square (f - g) = square f + square g - 2 * ∫ z, f z * g z := by
  simp only [square, Pi.sub_apply, sub_sq', mul_assoc]
  rw [integral_sub, integral_add (integrable_sq a) (integrable_sq c), integral_const_mul]
  exacts [(integrable_sq a).add (integrable_sq c), (a.mul c).integrable.const_mul 2]

theorem square_sub_le : square (f - g) ≤ 2 * square f + 2 * square g :=
  square_le a c _ _ fun z => by rw [Pi.sub_apply]; linarith [sq_nonneg (f z + g z)]

theorem continuous_pairing : Continuous fun y => ∫ z, f (y⁻¹ * z) * g z :=
  ((continuous_conv a (c.comp_homeomorph (.inv Z))).comp continuous_inv).congr fun y => by
    rw [← integral_inv_eq_self]; simp [Zeros.conv]

theorem pairing_conv (p : IsBdd β) : ∫ z, conv (half * β) f z * g z = ∫ y, β y * ((∫ z, f (y⁻¹ * z) * g z) * half y) := by
  have h := congrFun (conv_assoc (bdd_half p) a (c.comp_homeomorph (.inv Z))) 1
  have e (y) : conv f (g ∘ Homeomorph.inv Z) y = ∫ z, f (y * z) * g z := by rw [← integral_inv_eq_self]; simp [Zeros.conv]
  rw [conv_apply', conv_apply'] at h
  simp only [e] at h
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

end

theorem meanSquareTranslationDist_eq : meanSquareTranslationDist f x = 2 * (square f - ∫ z, f (z * x) * f z) := by
  rw [meanSquareTranslationDist, change_eq, square_sub (a.shift _) a, square_shift]; simp [shift]; ring

theorem wobble_le : meanSquareTranslationDist f x ≤ 4 * square f := by grw [meanSquareTranslationDist, change_eq, square_sub_le (a.shift _) a, square_shift]; linarith

include c in
theorem meanSquareTranslationDist_le_add : meanSquareTranslationDist f x ≤ 2 * meanSquareTranslationDist g x + 8 * square (g - f) := by
  have h := square_sub_le (bdd_change c x) (bdd_change (c.sub a) x)
  rw [show change g x - change (g - f) x = change f x by ext; simp [change]; ring] at h
  exact h.trans (by grw [← meanSquareTranslationDist, ← meanSquareTranslationDist, wobble_le (c.sub a)]; linarith)

theorem square_conv (p : IsPeak β) : square (conv (half * β) f) ≤ square f := by
  have c := (bdd_half p.bdd).conv a
  have e := pairing_conv a c p.bdd
  generalize conv (half * β) f = g at c e
  have h := p.integral_le (f := fun y => (∫ z, f (y⁻¹ * z) * g z) * half y) (g := fun y => (square f + square g) / 2 * half y)
    ((continuous_pairing a c).mul continuous_half) (by fun_prop) fun y _ => mul_le_mul_of_nonneg_right (by
      have h := (square_nonneg _).trans_eq (square_sub (a.isBdd_leftShift y) c)
      rw [show square (leftShift₂ y f) = square f from integral_mul_left_eq_self (f · ^ 2) _] at h
      simp only [leftShift₂] at h
      linarith) (half_pos' y).le
  rw [← e, p.integral_half, show ∫ z, g z * g z = square g by simp [square, sq]] at h
  linarith

theorem meanSquareTranslationDist_conv (p : IsPeak β) : meanSquareTranslationDist (half * conv β f) x ≤ meanSquareTranslationDist (half * f) x := by
  have c := bdd_half a
  rw [half_conv, meanSquareTranslationDist, change_eq, ← conv_shift, ← conv_sub (bdd_half p.bdd) (c.shift _) c, ← change_eq]
  exact square_conv (bdd_change c x) p

theorem tendsto_square : Tendsto (fun β => square (half * conv β f - half * f)) (peak Z) (𝓝 0) := by
  have c := bdd_half a
  simp only [half_conv]
  generalize half * f = g at c
  have t := ((tendsto_peak ((continuous_pairing c c).mul continuous_half)).const_sub (square g)).const_mul 2
  refine squeeze_zero' (.of_forall fun _ => square_nonneg _) (eventually_peak.mono fun β p => ?_) (t.trans_eq (by simp [square, sq]))
  grw [square_sub ((bdd_half p.bdd).conv c) c, pairing_conv c c p.bdd, square_conv c p]
  simp only [smul_eq_mul, Pi.mul_apply]; linarith

end

theorem meanSquareTranslationDist_lipschitz (Z : Flow) (b : ℝ) : ∃ C ≥ 0, ∀ (f : Z → ℝ) (K : ℝ), Within b f → (∀ x y, |f x - f y| ≤ K * dist x y) →
    ∀ x, meanSquareTranslationDist f x ≤ C * K ^ 2 * dist x 1 ^ 2 := by
  let u : Z → ℝ := {z | |Z.pos z| ≤ b}.indicator 1
  have a : IsBdd u := ⟨measurable_one.indicator (isCompact_within Z b).measurableSet, ⟨1, fun z => by by_cases h : |Z.pos z| ≤ b <;> simp [u, h]⟩,
    Within.compact (b := b) fun _ => mem_of_indicator_ne_zero (f := 1) (s := {z | |Z.pos z| ≤ b})⟩
  refine ⟨2 * square u, by linarith [square_nonneg u], fun f K w l x =>
    (square_le a (a.shift x⁻¹) ((K * dist x 1) ^ 2) ((K * dist x 1) ^ 2) fun z => ?_).trans_eq (by rw [square_shift]; ring)⟩
  have h : change f x z ^ 2 ≤ (K * dist x 1) ^ 2 := by grw [← sq_abs, ← dist_mul_left z, mul_one, ← l]; rfl
  by_cases p : |Z.pos z| ≤ b <;> by_cases q : |Z.pos (z * x)| ≤ b <;> simp only [shift, inv_inv, u, indicator_apply, mem_ofPred_eq, p, q] <;> simp
  · linarith [sq_nonneg (K * dist x 1)]
  · exact h
  · exact h
  · simp [change, w.zero p, w.zero q]

theorem weight_le (Z : Flow) {w : ℝ → ℝ} (d : ContDiff ℝ 1 w) (b c : ℝ) : ∃ C > 0, ∀ f : Z → ℝ, IsBdd f → Within b f →
    square (w ∘ Z.pos * f) ≤ C * square f ∧ ∀ x, |Z.pos x| ≤ c → meanSquareTranslationDist (w ∘ Z.pos * f) x ≤ C * (meanSquareTranslationDist f x + dist x 1 ^ 2 * square f) := by
  have k := isCompact_closedBall (0 : ℝ) (b + |c|)
  obtain ⟨M, p, l⟩ := (k.image d.continuous).isBounded.exists_pos_norm_le
  obtain ⟨L, lip⟩ := d.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact k
  replace l {t} (h : |t| ≤ b + |c|) : w t ^ 2 ≤ M ^ 2 + L ^ 2 :=
    le_add_of_le_of_nonneg (by grw [← sq_abs, ← l _ ⟨t, by simpa, rfl⟩]; rfl) (by positivity)
  refine ⟨2 * (M ^ 2 + L ^ 2), by positivity, fun f a s => ⟨?_, fun x h => ?_⟩⟩
  · refine (square_le a a (M ^ 2 + L ^ 2) (M ^ 2 + L ^ 2) fun z => le_add_of_le_of_nonneg ?_ (by positivity)).trans_eq (by ring)
    by_cases e : f z = 0
    · simp [e]
    · grw [← l (le_add_of_le_of_nonneg (s z e) (abs_nonneg c))]; simp [mul_pow]
  refine (square_le (bdd_change a x) a (2 * (M ^ 2 + L ^ 2)) (2 * ((M ^ 2 + L ^ 2) * dist x 1 ^ 2)) fun z => ?_).trans_eq (by rw [meanSquareTranslationDist]; ring)
  by_cases e : |Z.pos (z * x)| ≤ b + |c| ∧ |Z.pos z| ≤ b + |c|
  · have u : (w (Z.pos (z * x)) - w (Z.pos z)) ^ 2 ≤ (M ^ 2 + L ^ 2) * dist x 1 ^ 2 := by
      grw [← sq_abs, ← Real.dist_eq, lip.dist_le_mul _ (mem_closedBall_zero_iff.2 e.1) _ (mem_closedBall_zero_iff.2 e.2), Real.dist_eq,
        Z.abs_pos_sub_le, ← dist_mul_left z x, mul_one, mul_pow, ← sq_nonneg M, zero_add]
    grw [← u, ← l e.1]
    simp only [change, Pi.mul_apply, Function.comp]
    linarith [sq_nonneg (w (Z.pos (z * x)) * (f (z * x) - f z) - (w (Z.pos (z * x)) - w (Z.pos z)) * f z)]
  · have := Z.pos_mul z x
    simp [change, s.zero (z := z) (by grind), s.zero (z := z * x) (by grind)]

theorem half_le (Z : Flow) (b c : ℝ) : ∃ C > 0, ∀ f : Z → ℝ, IsBdd f → Within b f →
    square (half * f) ≤ C * square f ∧ ∀ x, |Z.pos x| ≤ c → meanSquareTranslationDist (half * f) x ≤ C * (meanSquareTranslationDist f x + dist x 1 ^ 2 * square f) :=
  weight_le Z (w := fun t => Real.exp (t / 2)) (by fun_prop) b c

theorem le_half (Z : Flow) (b c : ℝ) : ∃ C > 0, ∀ f : Z → ℝ, IsBdd f → Within b f → ∀ x, |Z.pos x| ≤ c →
    meanSquareTranslationDist f x ≤ C * (meanSquareTranslationDist (half * f) x + dist x 1 ^ 2 * square f) := by
  obtain ⟨C, p, h⟩ := weight_le Z (w := fun t => Real.exp (-(t / 2))) (by fun_prop) b c
  obtain ⟨D, q, k⟩ := half_le Z b c
  refine ⟨C * (D + 1), by positivity, fun f a w x l => ?_⟩
  have e : (fun t => Real.exp (-(t / 2))) ∘ Z.pos * (half * f) = f := by ext; simp [half, Real.exp_neg]
  have u := (h _ (bdd_half a) (w.mul _)).2 x l
  rw [e] at u
  grw [u, (k f a w).1, mul_assoc C]
  exact mul_le_mul_of_nonneg_left (by nlinarith [wobble_nonneg (half * f) x, mul_nonneg (sq_nonneg (dist x 1)) (square_nonneg f)]) p.le

end FiniteCoverTheory.Diffusion.Levy
