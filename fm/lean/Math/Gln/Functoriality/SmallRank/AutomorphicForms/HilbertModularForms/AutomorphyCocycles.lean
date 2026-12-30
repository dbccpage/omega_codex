import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.AutomorphyCocycles
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb)
variable {F : Type} [Field F] [NumberField F]

theorem gl2_real_det_eq (g : GL (Fin 2) ℝ) : g.val.det = g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 := Matrix.det_fin_two _

theorem den_ne (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) {s : ℂ} (hs : 0 < s.im) :
    (g.val 1 0 : ℂ) * s + g.val 1 1 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp at him hre
  rw [gl2_real_det_eq] at hg
  have h10 : g.val 1 0 = 0 := by
    rcases him with h | h
    · exact h
    · exact absurd h hs.ne'
  rw [h10] at hre hg
  simp at hre
  rw [hre] at hg
  simp at hg

theorem fractionalLinear_comp_eq (a b c d e f g h s : ℂ) (h1 : g * s + h ≠ 0) :
    ((a * e + b * g) * s + (a * f + b * h)) / ((c * e + d * g) * s + (c * f + d * h)) =
      (a * ((e * s + f) / (g * s + h)) + b) / (c * ((e * s + f) / (g * s + h)) + d) := by
  set t := (e * s + f) / (g * s + h) with ht
  have hN : e * s + f = t * (g * s + h) := by rw [ht, div_mul_cancel₀ _ h1]
  have n1 : (a * e + b * g) * s + (a * f + b * h) = (a * t + b) * (g * s + h) := by linear_combination a * hN
  have n2 : (c * e + d * g) * s + (c * f + d * h) = (c * t + d) * (g * s + h) := by linear_combination c * hN
  rw [n1, n2, mul_div_mul_right _ _ h1]

theorem mobius_mul_of_im_pos (g h : GL (Fin 2) ℝ) (hh : 0 < h.val.det) (hg : 0 < g.val.det) {s : ℂ} (hs : 0 < s.im) (hd : 0 < (moebiusAction₃ h s).im) :
    moebiusAction₃ (g * h) s = moebiusAction₃ g (moebiusAction₃ h s) := by
  have h1 := den_ne h hh hs
  simp only [moebiusAction₃, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  exact fractionalLinear_comp_eq _ _ _ _ _ _ _ _ _ h1

theorem im_moebius₂ (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) {s : ℂ} (hs : 0 < s.im) :
    (moebiusAction₃ g s).im = g.val.det * s.im / Complex.normSq ((g.val 1 0 : ℂ) * s + g.val 1 1) := by
  have h1 := den_ne g hg hs
  have h2 : Complex.normSq ((g.val 1 0 : ℂ) * s + g.val 1 1) ≠ 0 := by simpa [Complex.normSq_eq_zero] using h1
  rw [moebiusAction₃, Complex.div_im, gl2_real_det_eq]
  field_simp
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  ring

theorem im_mobius_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) {s : ℂ} (hs : 0 < s.im) : 0 < (moebiusAction₃ g s).im := by
  rw [im_moebius₂ g hg hs]
  have h1 := den_ne g hg hs
  exact div_pos (mul_pos hg hs) (Complex.normSq_pos.2 h1)

theorem automorphyFactor_mul_of_im_pos (g h : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (hh : 0 < h.val.det) {s : ℂ} (hs : 0 < s.im) :
    jj (g * h) s = jj g (moebiusAction₃ h s) * jj h s := by
  have h1 := den_ne h hh hs
  simp only [jj, moebiusAction₃]
  have e : (g * h).val.det = g.val.det * h.val.det := by rw [Units.val_mul, Matrix.det_mul]
  rw [e, Real.sqrt_mul hg.le]
  have s1 : ((√g.val.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hg).ne'
  have s2 : ((√h.val.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hh).ne'
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  field_simp
  ring

theorem automorphyFactor_ne_zero_of_im_pos (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) {s : ℂ} (hs : 0 < s.im) : jj g s ≠ 0 := by
  have s1 : ((√g.val.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hg).ne'
  exact div_ne_zero (den_ne g hg hs) s1

theorem norm_automorphyFactor_mul_sqrt_im (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) {s : ℂ} (hs : 0 < s.im) :
    ‖jj g s‖ * √(moebiusAction₃ g s).im = √s.im := by
  have h1 := den_ne g hg hs
  have hn : 0 < ‖(g.val 1 0 : ℂ) * s + g.val 1 1‖ := norm_pos_iff.2 h1
  rw [im_moebius₂ g hg hs, jj, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.normSq_eq_norm_sq, Real.sqrt_div (mul_pos hg hs).le, Real.sqrt_sq hn.le, Real.sqrt_mul hg.le]
  have := Real.sqrt_pos.2 hg
  field_simp

section pi
variable {k : ℕ}
abbrev HasPositiveDeterminants (u : RP F → GL (Fin 2) ℝ) : Prop := ∀ w, 0 < (u w).val.det
theorem up_act {u : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u) {z : Pt F} (hz : Up z) : Up (act u z) :=
  fun w => im_mobius_pos _ (hu w) (hz w)
theorem hasPositiveDeterminants_mul {u v : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u) (hv : HasPositiveDeterminants v) : HasPositiveDeterminants (u * v) := fun w => by
  show 0 < (u w * v w).val.det
  rw [Units.val_mul, Matrix.det_mul]
  exact mul_pos (hu w) (hv w)
theorem act_mul {u v : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u) (hv : HasPositiveDeterminants v) {z : Pt F} (hz : Up z) :
    act (u * v) z = act u (act v z) := funext fun w =>
  mobius_mul_of_im_pos (u w) (v w) (hv w) (hu w) (hz w) (im_mobius_pos _ (hv w) (hz w))
theorem weightFactor_mul {u v : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u) (hv : HasPositiveDeterminants v) {z : Pt F} (hz : Up z) :
    jk k (u * v) z = jk k u (act v z) * jk k v z := by
  simp only [jk]
  rw [← mul_pow, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun w _ => automorphyFactor_mul_of_im_pos (u w) (v w) (hu w) (hv w) (hz w)
theorem weightFactor_ne_zero {u : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u) {z : Pt F} (hz : Up z) : jk k u z ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun w _ => automorphyFactor_ne_zero_of_im_pos _ (hu w) (hz w))
theorem norm_weightFactor_mul_prod_sqrt_im {u : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u) {z : Pt F} (hz : Up z) :
    ‖jk k u z‖ * (∏ w, √(act u z w).im) ^ k = (∏ w, √(z w).im) ^ k := by
  simp only [jk, norm_pow, norm_prod]
  rw [← mul_pow, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun w _ => norm_automorphyFactor_mul_sqrt_im _ (hu w) (hz w)
end pi

theorem nn_val {A : Type} [CommRing A] (x : A) : (nn x : GL (Fin 2) A).val = !![1, x; 0, 1] := rfl
theorem nn_add {A : Type} [CommRing A] (x y : A) : (nn x * nn y : GL (Fin 2) A) = nn (x + y) := by
  apply Units.ext
  simp [nn_val, Matrix.mul_fin_two, add_comm]
theorem nn_zero {A : Type} [CommRing A] : (nn 0 : GL (Fin 2) A) = 1 := by
  apply Units.ext
  simp [nn_val, Matrix.one_fin_two]
theorem nn_inv {A : Type} [CommRing A] (x : A) : (nn x : GL (Fin 2) A)⁻¹ = nn (-x) := by
  rw [inv_eq_iff_mul_eq_one, nn_add]
  simp [nn_zero]
theorem det_nn (x : ℝ) : (nn x : GL (Fin 2) ℝ).val.det = 1 := by simp [nn_val, Matrix.det_fin_two]
theorem mobius_unipotent (x : ℝ) (s : ℂ) : moebiusAction₃ (nn x) s = s + x := by simp [moebiusAction₃, nn_val]
theorem jj_nn_eq_one (x : ℝ) (s : ℂ) : jj (nn x) s = 1 := by simp [jj, nn_val, Matrix.det_fin_two]
def tr (y : RP F → ℝ) : RP F → GL (Fin 2) ℝ := fun w => nn (y w)
theorem hasPositiveDeterminants_translation (y : RP F → ℝ) : HasPositiveDeterminants (tr y) := fun w => by simp [tr, det_nn]
theorem act_tr (y : RP F → ℝ) (z : Pt F) : act (tr y) z = fun w => z w + y w := funext fun w => mobius_unipotent _ _
theorem jk_tr_eq_one (k : ℕ) (y : RP F → ℝ) (z : Pt F) : jk k (tr y) z = 1 := by simp [jk, tr, jj_nn_eq_one]
theorem realEmbedding_matrix_mul (γ δ : GL (Fin 2) F) : re2 (γ * δ) = re2 γ * re2 δ := by
  funext w; simp [re2, map_mul]
theorem realEmbedding_matrix_one : re2 (1 : GL (Fin 2) F) = 1 := by funext w; simp [re2]
theorem realEmbedding_matrix_inv (γ : GL (Fin 2) F) : re2 γ⁻¹ = (re2 γ)⁻¹ := by funext w; simp [re2, map_inv]
theorem det_realEmbedding_eq (γ : GL (Fin 2) F) (w : RP F) : (re2 γ w).val.det = reE w γ.val.det := by
  show ((GeneralLinearGroup.map (reE w) γ).val).det = _
  simp [GeneralLinearGroup.map, Matrix.det_fin_two]
theorem hasPositiveDeterminants_realEmbedding {γ : GL (Fin 2) F} (h : Pos γ.val.det) : HasPositiveDeterminants (re2 γ) := fun w => by rw [det_realEmbedding_eq]; exact h w
theorem realEmbedding_unipotent (β : F) : re2 (nn β) = tr fun w => reE w β := by
  funext w
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [re2, tr, nn_val, GeneralLinearGroup.map]
theorem det_unipotent_eq_one₂ (β : F) : (nn β : GL (Fin 2) F).val.det = 1 := by simp [nn_val, Matrix.det_fin_two]
theorem pos_one : Pos (1 : F) := fun w => by simp
end SolubleTowers.AutomorphyCocycles
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SolubleTowers.AutomorphyCocycles
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem exists_sign (x : RP F → ℝˣ) : ∃ a : Fˣ, ∀ w, 0 < (x w : ℝ) * reE w (a : F) := by
  classical
  let s : InfinitePlace F → F := fun v => if h : v.IsReal then (if (x ⟨v, h⟩ : ℝ) < 0 then -1 else 1) else 1
  let t : (v : InfinitePlace F) → WithAbs v.1 := fun v => WithAbs.toAbs _ (s v)
  have hU : IsOpen (Set.pi Set.univ fun v => Metric.ball (t v) 1) :=
    isOpen_set_pi Set.finite_univ fun v _ => Metric.isOpen_ball
  obtain ⟨a, ha⟩ := (InfinitePlace.denseRange_algebraMap_pi F).exists_mem_open hU ⟨t, fun v _ => Metric.mem_ball_self one_pos⟩
  have key : ∀ w : RP F, |reE w a - reE w (s w.1)| < 1 := fun w => by
    have h := ha w.1 trivial
    rw [Metric.mem_ball, dist_eq_norm] at h
    have e : (algebraMap F ((v : InfinitePlace F) → WithAbs v.1) a) w.1 - t w.1 = WithAbs.toAbs _ (a - s w.1) := rfl
    rw [e, WithAbs.norm_toAbs_eq] at h
    have e2 : ‖reE w (a - s w.1)‖ = (w.1 : InfinitePlace F) (a - s w.1) := InfinitePlace.norm_embedding_of_isReal w.2 _
    have h' : (w.1 : InfinitePlace F) (a - s w.1) < 1 := h
    rw [← e2, Real.norm_eq_abs, map_sub] at h'
    exact h'
  have pos : ∀ w : RP F, 0 < (x w : ℝ) * reE w a := fun w => by
    have hk := key w
    have hs : s w.1 = if (x w : ℝ) < 0 then -1 else 1 := dif_pos w.2
    rw [hs] at hk
    have hx : (x w : ℝ) ≠ 0 := (x w).ne_zero
    by_cases hn : (x w : ℝ) < 0
    · rw [if_pos hn, map_neg, map_one] at hk
      have := (abs_lt.1 hk).2
      exact mul_pos_of_neg_of_neg hn (by linarith)
    · rw [if_neg hn, map_one] at hk
      have := (abs_lt.1 hk).1
      exact mul_pos (lt_of_le_of_ne (not_lt.1 hn) hx.symm) (by linarith)
  have ha0 : a ≠ 0 := fun e => by
    have := pos ⟨Classical.arbitrary (InfinitePlace F), IsTotallyReal.isReal _⟩
    simp [e] at this
  exact ⟨Units.mk0 a ha0, pos⟩

abbrev i0 : Pt F := fun _ => I
theorem up_i0 : Up (i0 : Pt F) := fun w => by simp
variable (k : ℕ) (a : FourierCoefficientFamily F)
def PositiveAdelicLift (u : RP F → GL (Fin 2) ℝ) (h : FiniteAdelicGL2₂ F) : ℂ := ser (a h) (act u i0) / jk k u i0
variable {k a}
theorem positiveAdelicLift_rational_invariant (ha : IsParallelWeightModularForm k a) {δ : GL (Fin 2) F} (hδ : Pos δ.val.det) {u : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u) (h : FiniteAdelicGL2₂ F) :
    PositiveAdelicLift k a (re2 δ * u) (ι δ * h) = PositiveAdelicLift k a u h := by
  unfold PositiveAdelicLift
  rw [act_mul (hasPositiveDeterminants_realEmbedding hδ) hu up_i0, weightFactor_mul (hasPositiveDeterminants_realEmbedding hδ) hu up_i0, ha.2 δ hδ h _ (up_act hu up_i0),
    mul_div_mul_left _ _ (weightFactor_ne_zero (hasPositiveDeterminants_realEmbedding hδ) (up_act hu up_i0))]
theorem det_diagonal_one (x : Fˣ) : (dd x 1 : GL (Fin 2) F).val.det = x := by
  simp [dd, Matrix.det_fin_two]
theorem exists_diagonal_hasPositiveDeterminants (u : RP F → GL (Fin 2) ℝ) : ∃ x : Fˣ, HasPositiveDeterminants (re2 (dd x 1) * u) := by
  obtain ⟨x, hx⟩ := exists_sign fun w => GeneralLinearGroup.det (u w)
  refine ⟨x, fun w => ?_⟩
  show 0 < (re2 (dd x 1) w * u w).val.det
  rw [Units.val_mul, Matrix.det_mul, det_realEmbedding_eq, det_diagonal_one, mul_comm]
  simpa using hx w
def gm (u : RP F → GL (Fin 2) ℝ) : GL (Fin 2) F := dd (exists_diagonal_hasPositiveDeterminants u).choose 1
theorem hasPositiveDeterminants_signCorrection_mul (u : RP F → GL (Fin 2) ℝ) : HasPositiveDeterminants (re2 (gm u) * u) := (exists_diagonal_hasPositiveDeterminants u).choose_spec
variable (k a)
def ph (g : GK F 2) : ℂ := PositiveAdelicLift k a (re2 (gm g.1.1) * g.1.1) (ι (gm g.1.1) * g.2)
variable {k a}
theorem pos_ratio {x y d : ℝ} (h1 : 0 < x * d) (h2 : 0 < y * d) : 0 < x / y := by
  have hd : d ≠ 0 := fun e => by simp [e] at h1
  have := div_pos h1 h2
  rwa [mul_div_mul_right _ _ hd] at this
theorem det_mul_det_pos_of_hasPositiveDeterminants {δ : GL (Fin 2) F} {u : RP F → GL (Fin 2) ℝ} (h : HasPositiveDeterminants (re2 δ * u)) (w : RP F) :
    0 < reE w δ.val.det * (u w).val.det := by
  have := h w
  rw [Pi.mul_apply, Units.val_mul, Matrix.det_mul, det_realEmbedding_eq] at this
  exact this
theorem Ph_rational_mul_eq_Ph_rational_mul (ha : IsParallelWeightModularForm k a) {δ γ : GL (Fin 2) F} {u : RP F → GL (Fin 2) ℝ} (hδ : HasPositiveDeterminants (re2 δ * u)) (hγ : HasPositiveDeterminants (re2 γ * u)) (h : FiniteAdelicGL2₂ F) :
    PositiveAdelicLift k a (re2 δ * u) (ι δ * h) = PositiveAdelicLift k a (re2 γ * u) (ι γ * h) := by
  have hp : Pos (δ * γ⁻¹).val.det := fun w => by
    have e : (δ * γ⁻¹).val.det = δ.val.det / γ.val.det := by
      rw [Units.val_mul, Matrix.det_mul, div_eq_mul_inv]
      congr 1
      have : γ.val.det * (γ⁻¹).val.det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
      exact eq_inv_of_mul_eq_one_right this
    rw [e, map_div₀]
    exact pos_ratio (det_mul_det_pos_of_hasPositiveDeterminants hδ w) (det_mul_det_pos_of_hasPositiveDeterminants hγ w)
  have := positiveAdelicLift_rational_invariant ha hp hγ (ι γ * h)
  rw [← mul_assoc, ← realEmbedding_matrix_mul, ← mul_assoc, ← map_mul, inv_mul_cancel_right] at this
  exact this
theorem adelicLift_eq_positiveAdelicLift (ha : IsParallelWeightModularForm k a) (g : GK F 2) {δ : GL (Fin 2) F} (hδ : HasPositiveDeterminants (re2 δ * g.1.1)) :
    ph k a g = PositiveAdelicLift k a (re2 δ * g.1.1) (ι δ * g.2) := (Ph_rational_mul_eq_Ph_rational_mul ha hδ (hasPositiveDeterminants_signCorrection_mul _) _).symm
theorem adelicLift_rational_invariant (ha : IsParallelWeightModularForm k a) (γ₀ : GL (Fin 2) F) (g : GK F 2) : ph k a (rationalToAdelicGL₄ F _ γ₀ * g) = ph k a g := by
  have e1 : (rationalToAdelicGL₄ F (Fin 2) γ₀ * g).1.1 = re2 γ₀ * g.1.1 := rfl
  have e2 : (rationalToAdelicGL₄ F (Fin 2) γ₀ * g).2 = ι γ₀ * g.2 := rfl
  have e3 : re2 (gm g.1.1 * γ₀⁻¹) * (rationalToAdelicGL₄ F (Fin 2) γ₀ * g).1.1 = re2 (gm g.1.1) * g.1.1 := by
    rw [e1, ← mul_assoc, ← realEmbedding_matrix_mul, inv_mul_cancel_right]
  have hg : HasPositiveDeterminants (re2 (gm g.1.1 * γ₀⁻¹) * (rationalToAdelicGL₄ F (Fin 2) γ₀ * g).1.1) := by
    rw [e3]; exact hasPositiveDeterminants_signCorrection_mul _
  rw [adelicLift_eq_positiveAdelicLift ha _ hg, e3, e2, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
  rfl
theorem pointMatrix_val_eq (s : ℂ) (h : 0 < s.im) : (mz s).val = !![s.im, s.re; 0, 1] := by
  have h' : s.im ≠ 0 := h.ne'
  simp only [mz, dif_pos h', Units.val_mul, nn_val]
  simp [dd, Matrix.mul_fin_two]
theorem det_pointMatrix (s : ℂ) (h : 0 < s.im) : (mz s).val.det = s.im := by simp [pointMatrix_val_eq s h, Matrix.det_fin_two]
theorem moebius_mz (s : ℂ) (h : 0 < s.im) : moebiusAction₃ (mz s) I = s := by
  simp only [moebiusAction₃, pointMatrix_val_eq s h]
  simp [mul_comm I, Complex.re_add_im]
  rw [add_comm]; exact Complex.re_add_im s
theorem automorphyFactor_pointMatrix_I (s : ℂ) (h : 0 < s.im) : jj (mz s) I = 1 / ((√s.im : ℝ) : ℂ) := by
  simp only [jj, det_pointMatrix s h, pointMatrix_val_eq s h]
  simp
theorem cl_eq (ha : IsParallelWeightModularForm k a) (g : FiniteAdelicGL2₂ F) {z : Pt F} (hz : Up z) : cl k (ph k a) g z = ser (a g) z := by
  set m : RP F → GL (Fin 2) ℝ := fun w => mz (z w) with hm
  have gm' : HasPositiveDeterminants m := fun w => by rw [hm]; simp only; rw [det_pointMatrix _ (hz w)]; exact hz w
  have h1 : HasPositiveDeterminants (re2 (1 : GL (Fin 2) F) * m) := by rw [realEmbedding_matrix_one, one_mul]; exact gm'
  unfold cl
  rw [adelicLift_eq_positiveAdelicLift ha ((m, 1), g) h1]
  simp only [realEmbedding_matrix_one, one_mul, map_one, PositiveAdelicLift]
  have e1 : act m i0 = z := funext fun w => moebius_mz _ (hz w)
  have e2 : jk k m i0 = (∏ w, (1 / ((√(z w).im : ℝ) : ℂ))) ^ k := by
    simp only [jk]; congr 1; exact Finset.prod_congr rfl fun w _ => automorphyFactor_pointMatrix_I _ (hz w)
  rw [e1, e2]
  have hP : (∏ w, ((√(z w).im : ℝ) : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ => by exact_mod_cast (Real.sqrt_pos.2 (hz w)).ne'
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const_one, one_div, inv_pow]
  field_simp
theorem adelicLift_of_det_pos (ha : IsParallelWeightModularForm k a) (g : GK F 2) (hg : ∀ w, 0 < (g.1.1 w).val.det) : ph k a g = PositiveAdelicLift k a g.1.1 g.2 := by
  have h1 : HasPositiveDeterminants (re2 (1 : GL (Fin 2) F) * g.1.1) := by rw [realEmbedding_matrix_one, one_mul]; exact hg
  rw [adelicLift_eq_positiveAdelicLift ha g h1]
  simp [realEmbedding_matrix_one]
theorem adelicLift_holomorphic (hS : FourierSeriesBasicProperties) (ha : IsParallelWeightModularForm k a) : IsHolomorphicOfParallelWeight k (ph k a) := by
  refine ⟨fun g hg => ?_, fun g z w hz => ?_⟩
  · rw [adelicLift_of_det_pos ha g hg, cl_eq ha _ (up_act hg up_i0), PositiveAdelicLift, div_mul_cancel₀ _ (weightFactor_ne_zero hg up_i0)]
  · refine (((hS F).2.2.2.2.2.1 _ (ha.1 g)).2 z w hz).congr fun s hs => ?_
    refine cl_eq ha g fun w' => ?_
    by_cases h : w' = w
    · subst h; simpa using hs
    · simpa [Function.update_of_ne h] using hz w'
theorem ph_mul_inf2_eq_Ph (ha : IsParallelWeightModularForm k a) (g : GK F 2) (h : FiniteAdelicGL2₂ F) : ph k a (g * finitePartInclusionGL2 h) = PositiveAdelicLift k a (re2 (gm g.1.1) * g.1.1) (ι (gm g.1.1) * g.2 * h) := by
  have e1 : (g * finitePartInclusionGL2 h).1.1 = g.1.1 := by
    show g.1.1 * 1 = g.1.1
    simp
  have e2 : (g * finitePartInclusionGL2 h).2 = g.2 * h := rfl
  have h1 : HasPositiveDeterminants (re2 (gm g.1.1) * (g * finitePartInclusionGL2 h).1.1) := by rw [e1]; exact hasPositiveDeterminants_signCorrection_mul _
  rw [adelicLift_eq_positiveAdelicLift ha _ h1, e1, e2, mul_assoc]
theorem ser_sum (hS : FourierSeriesBasicProperties) {J : Type} [Fintype J] (c : J → ℂ) (b : J → F → ℂ) (hb : ∀ j, HasPolynomialGrowthCoeffs (b j)) {z : Pt F} (hz : Up z) :
    ∑ j, c j * ser (b j) z = ser (∑ j, c j • b j) z := by
  simp only [ser]
  have : ∀ j, Summable fun ξ => c j * (b j ξ * ee ξ z) := fun j =>
    (((hS F).1 _ z (hb j) hz).of_norm).mul_left _
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun j _ => this j]
  refine tsum_congr fun ξ => ?_
  simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
theorem lin (hS : FourierSeriesBasicProperties) (ha : IsParallelWeightModularForm k a) {J : Type} [Fintype J] (c : J → ℂ) (h : J → FiniteAdelicGL2₂ F)
    (hr : ∀ g, ∑ j, c j • a (g * h j) = 0) (g : GK F 2) : ∑ j, c j * ph k a (g * finitePartInclusionGL2 (h j)) = 0 := by
  simp only [ph_mul_inf2_eq_Ph ha, PositiveAdelicLift]
  have hU := hasPositiveDeterminants_signCorrection_mul g.1.1
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ser_sum hS c _ (fun j => ha.1 _) (up_act hU up_i0), hr]
  simp [ser]
end SolubleTowers.AutomorphyCocycles
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace SolubleTowers.AutomorphyCocycles
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {k : ℕ} {a : FourierCoefficientFamily F}

theorem scalar_eq_diagonal {A : Type} [CommRing A] (r : Aˣ) : GeneralLinearGroup.scalar (Fin 2) r = dd r r := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dd, GeneralLinearGroup.scalar]
theorem scalar_diagonal_mul_val {A : Type} [CommRing A] (r : Aˣ) (g : GL (Fin 2) A) (i j : Fin 2) : (dd r r * g).val i j = r * g.val i j := by
  fin_cases i <;> fin_cases j <;> simp [dd, Matrix.mul_apply, Fin.sum_univ_two]
theorem scalar_diagonal_mul_comm {A : Type} [CommRing A] (r : Aˣ) (g : GL (Fin 2) A) : dd r r * g = g * dd r r := by
  apply Units.ext
  ext i j
  rw [scalar_diagonal_mul_val]
  fin_cases i <;> fin_cases j <;> simp [dd, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
theorem det_scalar_diagonal_mul (r : ℝˣ) (g : GL (Fin 2) ℝ) : (dd r r * g).val.det = (r : ℝ) ^ 2 * g.val.det := by
  rw [gl2_real_det_eq, gl2_real_det_eq]
  simp only [scalar_diagonal_mul_val]
  ring
theorem mob_scalar_mul (r : ℝˣ) (g : GL (Fin 2) ℝ) (s : ℂ) : moebiusAction₃ (dd r r * g) s = moebiusAction₃ g s := by
  have hr : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r.ne_zero
  simp only [moebiusAction₃, scalar_diagonal_mul_val]
  push_cast
  rw [← mul_div_mul_left (g.val 0 0 * s + g.val 0 1 : ℂ) _ hr]
  congr 1 <;> ring
theorem jj_scalar_mul_eq_sign_mul (r : ℝˣ) (g : GL (Fin 2) ℝ) (hg : 0 < g.val.det) (s : ℂ) : jj (dd r r * g) s = (((r : ℝ) / |(r : ℝ)| : ℝ) : ℂ) * jj g s := by
  have hr : |(r : ℝ)| ≠ 0 := abs_ne_zero.2 r.ne_zero
  have hr' : ((|(r : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr
  have hd : ((√g.val.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hg).ne'
  simp only [jj, scalar_diagonal_mul_val, det_scalar_diagonal_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  push_cast
  field_simp
theorem ser_smul (t : ℂ) (c : F → ℂ) (z : Pt F) : ser (t • c) z = t * ser c z := by
  simp only [ser, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact tsum_mul_left
theorem adelicLift_central_smul {K : Subgroup (FiniteAdelicGL2₂ F)} {ω : (FiniteAdeles₄ F)ˣ →* ℂˣ} (ha : IsHilbertCuspForm k K ω a) (z : IdeleGroup₃ F) :
    ∃ c : ℂ, ∀ g, ph k a (scA z * g) = c * ph k a g := by
  set E : ℂ := ∏ w, ((((z.1.1 w : ℝˣ) : ℝ) / |((z.1.1 w : ℝˣ) : ℝ)| : ℝ) : ℂ) with hE
  refine ⟨(ω z.2 : ℂ) / E ^ k, fun g => ?_⟩
  have hM := ha.1
  set γ := gm g.1.1 with hγ
  set U := re2 γ * g.1.1 with hU
  have hUp : HasPositiveDeterminants U := hasPositiveDeterminants_signCorrection_mul _
  set v : RP F → GL (Fin 2) ℝ := fun w => dd (z.1.1 w) (z.1.1 w) with hv
  have e1 : (scA z * g : GK F 2).1.1 = v * g.1.1 := by
    funext w
    show GeneralLinearGroup.scalar (Fin 2) (z.1.1 w) * g.1.1 w = _
    rw [scalar_eq_diagonal]; rfl
  have e2 : (scA z * g : GK F 2).2 = dd z.2 z.2 * g.2 := by
    show GeneralLinearGroup.scalar (Fin 2) z.2 * g.2 = _
    rw [scalar_eq_diagonal]
  have e3 : re2 γ * (v * g.1.1) = v * U := by
    funext w
    simp only [Pi.mul_apply, hU, hv]
    rw [← mul_assoc, ← scalar_diagonal_mul_comm, mul_assoc]
  have e4 : ι γ * (dd z.2 z.2 * g.2) = dd z.2 z.2 * (ι γ * g.2) := by
    rw [← mul_assoc, ← scalar_diagonal_mul_comm, mul_assoc]
  have hg : HasPositiveDeterminants (re2 γ * (scA z * g : GK F 2).1.1) := by
    rw [e1, e3]
    intro w
    show 0 < (dd (z.1.1 w) (z.1.1 w) * U w).val.det
    rw [det_scalar_diagonal_mul]
    exact mul_pos (by have := (z.1.1 w).ne_zero; positivity) (hUp w)
  rw [adelicLift_eq_positiveAdelicLift hM _ hg, e1, e2, e3, e4, adelicLift_eq_positiveAdelicLift hM g (hasPositiveDeterminants_signCorrection_mul _)]
  simp only [PositiveAdelicLift]
  have a1 : act (v * U) i0 = act U i0 := funext fun w => mob_scalar_mul _ _ _
  have a2 : jk k (v * U) i0 = E ^ k * jk k U i0 := by
    simp only [jk]
    rw [← mul_pow, hE, ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun w _ => jj_scalar_mul_eq_sign_mul _ _ (hUp w) _
  rw [a1, a2, ha.2.2.2 z.2 (ι γ * g.2), ser_smul]
  have hEne : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => by
    have h1 := (z.1.1 w).ne_zero
    have h2 : |((z.1.1 w : ℝˣ) : ℝ)| ≠ 0 := abs_ne_zero.2 h1
    exact_mod_cast div_ne_zero h1 h2
  rw [← hU]
  have hJ := weightFactor_ne_zero (k := k) hUp (up_i0 (F := F))
  field_simp
  rfl
theorem norm_Ph_eq_norm_ser_mul_prod_sqrt_im_pow {u : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u) (h : FiniteAdelicGL2₂ F) :
    ‖PositiveAdelicLift k a u h‖ = ‖ser (a h) (act u i0)‖ * (∏ w, √(act u i0 w).im) ^ k := by
  have h1 := norm_weightFactor_mul_prod_sqrt_im (k := k) hu (up_i0 (F := F))
  simp only [Complex.I_im, Real.sqrt_one, Finset.prod_const_one, one_pow] at h1
  have h2 : ‖jk k u i0‖ ≠ 0 := norm_ne_zero_iff.2 (weightFactor_ne_zero hu up_i0)
  rw [PositiveAdelicLift, norm_div, div_eq_mul_inv]
  congr 1
  exact (eq_inv_of_mul_eq_one_right h1).symm ▸ rfl
theorem norm_adelicLift_le {B : ℝ} (ha : IsParallelWeightModularForm k a) (hB : ∀ g z, Up z → ‖ser (a g) z‖ * (∏ w, √(z w).im) ^ k ≤ B) (g : GK F 2) : ‖ph k a g‖ ≤ B := by
  have hu := hasPositiveDeterminants_signCorrection_mul g.1.1
  rw [ph, norm_Ph_eq_norm_ser_mul_prod_sqrt_im_pow hu]
  exact hB _ _ (up_act hu up_i0)
theorem a_loc {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) (hi : ∀ u ∈ K, ∀ g, a (g * u) = a g) (h₀ : FiniteAdelicGL2₂ F) :
    ∀ᶠ h in 𝓝 h₀, a h = a h₀ := by
  have hc : Continuous fun h : FiniteAdelicGL2₂ F => h₀⁻¹ * h := continuous_const.mul continuous_id
  have hm : (fun h : FiniteAdelicGL2₂ F => h₀⁻¹ * h) ⁻¹' (K : Set (FiniteAdelicGL2₂ F)) ∈ 𝓝 h₀ :=
    (hK.preimage hc).mem_nhds (by simp [K.one_mem])
  filter_upwards [hm] with h hh
  have := hi _ hh h₀
  rw [mul_inv_cancel_left] at this
  exact this
theorem cE (w : RP F) (i j : Fin 2) : Continuous fun u : RP F → GL (Fin 2) ℝ => (u w).val i j :=
  (Units.continuous_val.comp (continuous_apply w)).matrix_elem i j
theorem cD (w : RP F) : Continuous fun u : RP F → GL (Fin 2) ℝ => (u w).val.det :=
  (Units.continuous_val.comp (continuous_apply w)).matrix_det
theorem cC (w : RP F) (i j : Fin 2) : Continuous fun u : RP F → GL (Fin 2) ℝ => (((u w).val i j : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (cE w i j)
theorem cont_act {u₀ : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u₀) : ContinuousAt (fun u => act u i0) u₀ := by
  refine continuousAt_pi.2 fun w => ?_
  simp only [act, moebiusAction₃]
  refine ContinuousAt.div ?_ ?_ (den_ne _ (hu w) (by simp))
  · exact (((cC w 0 0).mul continuous_const).add (cC w 0 1)).continuousAt
  · exact (((cC w 1 0).mul continuous_const).add (cC w 1 1)).continuousAt
theorem continuousAt_weightFactor {u₀ : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u₀) : ContinuousAt (fun u => jk k u i0) u₀ := by
  simp only [jk]
  refine ContinuousAt.pow ?_ _
  refine tendsto_finsetProd _ fun w _ => ?_
  simp only [jj]
  refine ContinuousAt.div ?_ ?_ ?_
  · exact (((cC w 1 0).mul continuous_const).add (cC w 1 1)).continuousAt
  · exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (cD w))).continuousAt
  · exact_mod_cast (Real.sqrt_pos.2 (hu w)).ne'
theorem open_up : IsOpen {z : Pt F | Up z} := by
  have : {z : Pt F | Up z} = ⋂ w, {z | 0 < (z w).im} := by ext z; simp [Up]
  rw [this]
  exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply w))
theorem isOpen_hasPositiveDeterminants : IsOpen {u : RP F → GL (Fin 2) ℝ | HasPositiveDeterminants u} := by
  have : {u : RP F → GL (Fin 2) ℝ | HasPositiveDeterminants u} = ⋂ w, {u | 0 < (u w).val.det} := by ext z; simp [HasPositiveDeterminants]
  rw [this]
  exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (cD w)
theorem continuousAt_positiveAdelicLift (hS : FourierSeriesBasicProperties) {c : FourierCoefficientFamily F} (hc : ∀ g, HasPolynomialGrowthCoeffs (c g)) (h : FiniteAdelicGL2₂ F) {u₀ : RP F → GL (Fin 2) ℝ} (hu : HasPositiveDeterminants u₀) :
    ContinuousAt (fun u => PositiveAdelicLift k c u h) u₀ := by
  simp only [PositiveAdelicLift]
  refine ContinuousAt.div ?_ (continuousAt_weightFactor hu) (weightFactor_ne_zero hu up_i0)
  have h1 : ContinuousAt (ser (c h)) (act u₀ i0) :=
    ((hS F).2.2.2.2.2.1 _ (hc h)).1.continuousAt (open_up.mem_nhds (up_act hu up_i0))
  exact ContinuousAt.comp (f := fun u => act u i0) h1 (cont_act hu)
theorem continuous_adelicLift (hS : FourierSeriesBasicProperties) {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) (ha : IsParallelWeightModularForm k a) (hi : ∀ u ∈ K, ∀ g, a (g * u) = a g) :
    Continuous (ph k a) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  set γ := gm g₀.1.1
  have hp : Continuous fun g : GK F 2 => re2 γ * g.1.1 := continuous_const.mul (continuous_fst.comp continuous_fst)
  have hq : Continuous fun g : GK F 2 => ι γ * g.2 := continuous_const.mul continuous_snd
  have h0 : HasPositiveDeterminants (re2 γ * g₀.1.1) := hasPositiveDeterminants_signCorrection_mul _
  have e1 : ∀ᶠ g in 𝓝 g₀, HasPositiveDeterminants (re2 γ * g.1.1) := hp.continuousAt.eventually (isOpen_hasPositiveDeterminants.mem_nhds h0)
  have e2 : ∀ᶠ g in 𝓝 g₀, a (ι γ * g.2) = a (ι γ * g₀.2) := hq.continuousAt.eventually (a_loc hK hi _)
  have hc : ContinuousAt (fun g : GK F 2 => PositiveAdelicLift k a (re2 γ * g.1.1) (ι γ * g₀.2)) g₀ :=
    ContinuousAt.comp (f := fun g : GK F 2 => re2 γ * g.1.1) (continuousAt_positiveAdelicLift hS ha.1 _ h0) hp.continuousAt
  refine hc.congr ?_
  filter_upwards [e1, e2] with g h1 h2
  rw [adelicLift_eq_positiveAdelicLift ha g h1]
  simp only [PositiveAdelicLift, h2]
theorem gr_zero : HasPolynomialGrowthCoeffs (0 : F → ℂ) := ⟨1, 0, 0, one_pos, fun ξ => by simp⟩
theorem adelicLift_ne_zero (hS : FourierSeriesBasicProperties) (ha : IsParallelWeightModularForm k a) (h0 : a ≠ 0) : ph k a ≠ 0 := by
  intro hz
  apply h0
  funext g
  refine (hS F).2.1 _ _ (ha.1 g) gr_zero fun z hz' => ?_
  rw [← cl_eq ha g hz', cl, hz]
  simp [ser]
end SolubleTowers.AutomorphyCocycles
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter MeasureTheory
open scoped Classical Topology Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace SolubleTowers.AutomorphyCocycles
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb)

theorem int_zero {U ι : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U] [Countable ι]
    {Γ : Subgroup U} [Countable Γ] {ν : Measure U} [ν.IsMulLeftInvariant] {E : Set U} (hE : IsFundamentalDomain Γ E ν) (h1 : ν E = 1)
    (hcomm : ∀ x y : U, x * y = y * x) (T : ι → U → ℂ) (hc : ∀ i, Continuous (T i)) (hinv : ∀ i (v : Γ) u, T i (v • u) = T i u)
    {b : ι → ℝ} (hb : Summable b) (hbd : ∀ i, ∀ u ∈ E, ‖T i u‖ ≤ b i)
    (hz : ∀ i, (∀ u, T i u = 0) ∨ ∃ u₀, ∀ u, T i (u₀ * u) = -T i u) : ∫ u in E, ∑' i, T i u ∂ν = 0 := by
  have step : ∀ i, ∫ u in E, T i u ∂ν = 0 := fun i => by
    rcases hz i with h | ⟨u₀, h⟩
    · simp [h]
    · haveI : SMulCommClass U Γ U := ⟨fun x v y => by
        show x * (v.1 * y) = v.1 * (x * y)
        rw [← mul_assoc, hcomm x, mul_assoc]⟩
      have hE' : IsFundamentalDomain Γ (u₀ • E) ν := hE.smul_of_comm u₀
      have e1 := hE.setIntegral_eq hE' (hinv i)
      have e2 := (measurePreserving_mul_left ν u₀).setIntegral_preimage_emb (measurableEmbedding_mulLeft u₀) (T i) (u₀ • E)
      have e3 : (fun x => u₀ * x) ⁻¹' (u₀ • E) = E := by
        ext x
        simp [Set.mem_smul_set_iff_inv_smul_mem]
      rw [e3] at e2
      simp only [h, integral_neg] at e2
      have : ∫ u in E, T i u ∂ν = -∫ u in E, T i u ∂ν := by rw [e2]; exact e1
      have h2 : (2 : ℂ) * ∫ u in E, T i u ∂ν = 0 := by linear_combination this
      simpa using h2
  haveI : IsFiniteMeasure (ν.restrict E) := ⟨by simp [h1]⟩
  have hs := hasSum_integral_of_dominated_convergence (μ := ν.restrict E) (F := T) (f := fun u => ∑' i, T i u) (fun i _ => b i)
    (fun i => (hc i).aestronglyMeasurable)
    (fun i => (ae_restrict_iff'₀ hE.nullMeasurableSet).2 (ae_of_all _ (hbd i)))
    (ae_of_all _ fun _ => hb) (integrable_const _)
    ((ae_restrict_iff'₀ hE.nullMeasurableSet).2 (ae_of_all _ fun u hu =>
      (Summable.of_norm_bounded hb fun i => hbd i u hu).hasSum))
  simp only [step] at hs
  exact hs.unique hasSum_zero |>.symm ▸ rfl

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {k : ℕ} {a : FourierCoefficientFamily F}

theorem traceExp_add_real (ξ : F) (z : Pt F) (y : RP F → ℝ) : ee ξ (fun w => z w + y w) = ee ξ z * ee ξ (fun w => (y w : ℂ)) := by
  simp only [ee]
  rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  simp only [mul_add]
theorem ee_ofReal_eq_exp (ξ : F) (y : RP F → ℝ) : ee ξ (fun w => (y w : ℂ)) = Complex.exp (((2 * Real.pi * ∑ w, reE w ξ * y w : ℝ) : ℂ) * I) := by
  simp only [ee]
  congr 1
  push_cast
  ring
theorem norm_traceExp_real (ξ : F) (y : RP F → ℝ) : ‖ee ξ (fun w => (y w : ℂ))‖ = 1 := by
  rw [ee_ofReal_eq_exp, Complex.norm_exp_ofReal_mul_I]
theorem norm_traceExp_add_real (ξ : F) (z : Pt F) (y : RP F → ℝ) : ‖ee ξ (fun w => z w + y w)‖ = ‖ee ξ z‖ := by
  rw [traceExp_add_real, norm_mul, norm_traceExp_real, mul_one]
theorem continuous_traceExp (ξ : F) : Continuous (ee ξ : Pt F → ℂ) := by
  unfold ee
  refine Complex.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun w _ => continuous_const.mul (continuous_apply w)
theorem coef_shift (hS : FourierSeriesBasicProperties) (ha : IsParallelWeightModularForm k a) (β : F) (h : FiniteAdelicGL2₂ F) (ξ : F) {z : Pt F} (hz : Up z) :
    a (ι (nn β) * h) ξ * ee ξ (act (re2 (nn β)) z) = a h ξ * ee ξ z := by
  set y : RP F → ℝ := fun w => reE w β with hy
  set c' : F → ℂ := fun ξ => a (ι (nn β) * h) ξ * ee ξ (fun w => (y w : ℂ)) with hc'
  have hgr : HasPolynomialGrowthCoeffs c' := by
    obtain ⟨N, A, C, hN, hh⟩ := ha.1 (ι (nn β) * h)
    refine ⟨N, A, C, hN, fun ξ => ⟨fun hne => (hh ξ).1 (left_ne_zero_of_mul hne), ?_⟩⟩
    rw [hc', norm_mul, norm_traceExp_real, mul_one]
    exact (hh ξ).2
  have hact : ∀ z : Pt F, act (re2 (nn β)) z = fun w => z w + y w := fun z => by rw [realEmbedding_unipotent, act_tr]
  have hser : ∀ z, Up z → ser c' z = ser (a h) z := fun z hz => by
    have h1 := ha.2 (nn β) (by rw [det_unipotent_eq_one₂]; exact pos_one) h z hz
    rw [realEmbedding_unipotent, jk_tr_eq_one, one_mul] at h1
    rw [← h1, act_tr]
    refine tsum_congr fun ξ => ?_
    rw [traceExp_add_real, hc']
    simp only [mul_assoc, mul_comm (ee ξ z)]
    rfl
  have hcc : c' = a h := (hS F).2.1 _ _ hgr (ha.1 h) hser
  rw [← hcc, hact, traceExp_add_real, hc']
  simp only [mul_assoc, mul_comm (ee ξ z)]
theorem diagonal_mul_unipotent_eq {A : Type} [CommRing A] (t : Aˣ) (x : A) : (dd t 1 * nn x : GL (Fin 2) A) = nn (t * x) * dd t 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dd, nn_val, Matrix.mul_apply, Fin.sum_univ_two]
theorem realEmbedding_diagonal_mul_translation (t : Fˣ) (x : RP F → ℝ) : re2 (dd t 1) * tr x = tr (fun w => reE w (t : F) * x w) * re2 (dd t 1) := by
  funext w
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [re2, tr, dd, nn_val, GeneralLinearGroup.map, Matrix.mul_apply, Fin.sum_univ_two]
variable (a)
def Tm (γ : GL (Fin 2) F) (G : GK F 2) (ξ : F) (u : GK F 2) : ℂ :=
  a (ι γ * u.2 * G.2) ξ * ee ξ (act (re2 γ * u.1.1 * G.1.1) i0)
variable {a}
def IsUpperUnipotent₂ (u : GK F 2) : Prop := ∃ (x : RP F → ℝ) (b : FiniteAdeles₄ F), u.1.1 = tr x ∧ u.2 = nn b
theorem tr_add (x y : RP F → ℝ) : (tr x * tr y : RP F → GL (Fin 2) ℝ) = tr (x + y) := by
  funext w; exact nn_add _ _
theorem diagonal_mul_translation_mul_eq {t : Fˣ} {G : GK F 2} (hG : HasPositiveDeterminants (re2 (dd t 1) * G.1.1)) (x : RP F → ℝ) :
    re2 (dd t 1) * tr x * G.1.1 = tr (fun w => reE w (t : F) * x w) * (re2 (dd t 1) * G.1.1) := by
  rw [realEmbedding_diagonal_mul_translation, mul_assoc]
theorem hasPositiveDeterminants_diagonal_translation {t : Fˣ} {G : GK F 2} (hG : HasPositiveDeterminants (re2 (dd t 1) * G.1.1)) (x : RP F → ℝ) : HasPositiveDeterminants (re2 (dd t 1) * tr x * G.1.1) := by
  rw [diagonal_mul_translation_mul_eq hG]; exact hasPositiveDeterminants_mul (hasPositiveDeterminants_translation _) hG
theorem ph_eq_tsum_Tm_div_jk (hS : FourierSeriesBasicProperties) (ha : IsParallelWeightModularForm k a) {t : Fˣ} {G u : GK F 2} (hG : HasPositiveDeterminants (re2 (dd t 1) * G.1.1)) (hu : IsUpperUnipotent₂ u) :
    ph k a (u * G) = (∑' ξ, Tm a (dd t 1) G ξ u) / jk k (re2 (dd t 1) * G.1.1) i0 := by
  obtain ⟨x, b, h1, h2⟩ := hu
  have e1 : (u * G).1.1 = u.1.1 * G.1.1 := rfl
  have e2 : (u * G).2 = u.2 * G.2 := rfl
  have hg : HasPositiveDeterminants (re2 (dd t 1) * (u * G).1.1) := by
    rw [e1, ← mul_assoc, h1]; exact hasPositiveDeterminants_diagonal_translation hG x
  rw [adelicLift_eq_positiveAdelicLift ha _ hg, PositiveAdelicLift, e1, e2, ← mul_assoc, ← mul_assoc, h1]
  simp only [Tm, ser, h1]
  congr 1
  rw [diagonal_mul_translation_mul_eq hG, weightFactor_mul (hasPositiveDeterminants_translation _) hG up_i0, jk_tr_eq_one, one_mul]
theorem Tm_rational_translate (hS : FourierSeriesBasicProperties) (ha : IsParallelWeightModularForm k a) {t : Fˣ} {G u : GK F 2} (hG : HasPositiveDeterminants (re2 (dd t 1) * G.1.1)) (hu : IsUpperUnipotent₂ u) (β ξ : F) :
    Tm a (dd t 1) G ξ (rationalToAdelicGL₄ F _ (nn β) * u) = Tm a (dd t 1) G ξ u := by
  obtain ⟨x, b, h1, h2⟩ := hu
  have e1 : (rationalToAdelicGL₄ F (Fin 2) (nn β) * u).1.1 = re2 (nn β) * u.1.1 := rfl
  have e2 : (rationalToAdelicGL₄ F (Fin 2) (nn β) * u).2 = ι (nn β) * u.2 := rfl
  have hV : HasPositiveDeterminants (re2 (dd t 1) * u.1.1 * G.1.1) := by rw [h1]; exact hasPositiveDeterminants_diagonal_translation hG x
  have hn : HasPositiveDeterminants (re2 (nn ((t : F) * β))) := hasPositiveDeterminants_realEmbedding (by rw [det_unipotent_eq_one₂]; exact pos_one)
  have a1 : re2 (dd t 1) * (re2 (nn β) * u.1.1) * G.1.1 = re2 (nn ((t : F) * β)) * (re2 (dd t 1) * u.1.1 * G.1.1) := by
    rw [← mul_assoc (re2 (dd t 1)), ← realEmbedding_matrix_mul, diagonal_mul_unipotent_eq, realEmbedding_matrix_mul]
    simp only [mul_assoc]
  have a2 : ι (dd t 1) * (ι (nn β) * u.2) * G.2 = ι (nn ((t : F) * β)) * (ι (dd t 1) * u.2 * G.2) := by
    rw [← mul_assoc (ι (dd t 1)), ← map_mul, diagonal_mul_unipotent_eq, map_mul]
    simp only [mul_assoc]
  simp only [Tm, e1, e2]
  rw [a1, a2, act_mul hn hV up_i0]
  exact coef_shift hS ha _ _ ξ (up_act hV up_i0)
theorem Tm_real_translate_eq_neg {t : Fˣ} {G : GK F 2} (hG : HasPositiveDeterminants (re2 (dd t 1) * G.1.1)) {ξ : F} (hξ : ξ ≠ 0) :
    ∃ y : RP F → ℝ, ∀ u' : GK F 2, IsUpperUnipotent₂ u' → Tm a (dd t 1) G ξ (((tr y, 1), 1) * u') = -Tm a (dd t 1) G ξ u' := by
  let w₀ : RP F := ⟨Classical.arbitrary (InfinitePlace F), IsTotallyReal.isReal _⟩
  have h1 : reE w₀ ξ ≠ 0 := (map_ne_zero _).2 hξ
  have h2 : reE w₀ (t : F) ≠ 0 := (map_ne_zero _).2 t.ne_zero
  refine ⟨fun w => if w = w₀ then 1 / (2 * reE w₀ (t : F) * reE w₀ ξ) else 0, fun u' hu' => ?_⟩
  set y : RP F → ℝ := fun w => if w = w₀ then 1 / (2 * reE w₀ (t : F) * reE w₀ ξ) else 0 with hy
  obtain ⟨x, b, e1, e2⟩ := hu'
  have c1 : (((tr y, 1), 1) * u' : GK F 2).1.1 = tr y * u'.1.1 := rfl
  have c2 : (((tr y, 1), 1) * u' : GK F 2).2 = 1 * u'.2 := rfl
  have hV : HasPositiveDeterminants (re2 (dd t 1) * u'.1.1 * G.1.1) := by rw [e1]; exact hasPositiveDeterminants_diagonal_translation hG x
  set ty : RP F → ℝ := fun w => reE w (t : F) * y w with hty
  have a1 : re2 (dd t 1) * (tr y * u'.1.1) * G.1.1 = tr ty * (re2 (dd t 1) * u'.1.1 * G.1.1) := by
    rw [← mul_assoc (re2 (dd t 1)), realEmbedding_diagonal_mul_translation]
    simp only [mul_assoc, hty]
  simp only [Tm, c1, c2, one_mul]
  rw [a1, act_mul (hasPositiveDeterminants_translation _) hV up_i0, act_tr, traceExp_add_real, ee_ofReal_eq_exp]
  have hsum : ∑ w, reE w ξ * ty w = 1 / 2 := by
    rw [Finset.sum_eq_single w₀]
    · simp only [hty, hy, if_true]
      field_simp
    · intro w _ hw
      simp [hty, hy, hw]
    · simp
  rw [hsum]
  have : (((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * I) = Real.pi * I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]
  ring
end SolubleTowers.AutomorphyCocycles
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter MeasureTheory
open scoped Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace SolubleTowers.AutomorphyCocycles
open SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {k : ℕ} {a : FourierCoefficientFamily F}

instance emptyCP : IsEmpty (CP F) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)⟩
theorem count_F : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
theorem count_GL : Countable (GL (Fin 2) F) := by
  haveI := count_F (F := F)
  haveI : Countable (Matrix (Fin 2) (Fin 2) F) := inferInstanceAs (Countable (Fin 2 → Fin 2 → F))
  exact (Units.val_injective (α := Matrix (Fin 2) (Fin 2) F)).countable
theorem rad_nn {A : Type} [CommRing A] {wt : Fin 2 → ℤ} (hw : wt 1 < wt 0) (g : GL (Fin 2) A) (h : SymplecticTransfer.Rad wt g.val) :
    g = nn (g.val 0 1) := by
  have h0 := h 0 0 le_rfl
  have h1 := h 1 1 le_rfl
  have h2 := h 1 0 hw.le
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all [nn_val]
theorem rad_one {A : Type} [CommRing A] (wt : Fin 2 → ℤ) : SymplecticTransfer.Rad wt (1 : GL (Fin 2) A).val := fun _ _ _ => rfl
theorem rad_of_nn {A : Type} [CommRing A] {wt : Fin 2 → ℤ} (hw : wt 1 < wt 0) (x : A) : SymplecticTransfer.Rad wt (nn x : GL (Fin 2) A).val := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nn_val]
  exact absurd hij (not_le.2 hw)
theorem isUpperUnipotent_of_mem_radical {wt : Fin 2 → ℤ} (hw : wt 1 < wt 0) {g : GK F 2} (hg : g ∈ adelicUnipotentRadical F (Fin 2) wt) : IsUpperUnipotent₂ g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    refine ⟨fun w => (x.1.1 w).val 0 1, x.2.val 0 1, funext fun w => rad_nn hw _ (hx.1 w), rad_nn hw _ hx.2.2⟩
  | one =>
    refine ⟨0, 0, funext fun w => ?_, nn_zero.symm⟩
    exact nn_zero.symm
  | mul x y _ _ hx hy =>
    obtain ⟨x1, b1, e1, e2⟩ := hx
    obtain ⟨x2, b2, e3, e4⟩ := hy
    refine ⟨x1 + x2, b1 + b2, ?_, ?_⟩
    · show x.1.1 * y.1.1 = _
      rw [e1, e3, tr_add]
    · show x.2 * y.2 = _
      rw [e2, e4, nn_add]
  | inv x _ hx =>
    obtain ⟨x1, b1, e1, e2⟩ := hx
    refine ⟨-x1, -b1, ?_, ?_⟩
    · show (x.1.1)⁻¹ = _
      rw [e1]
      funext w
      exact nn_inv _
    · show (x.2)⁻¹ = _
      rw [e2, nn_inv]
theorem IsUpperUnipotent₂.comm {u u' : GK F 2} (h : IsUpperUnipotent₂ u) (h' : IsUpperUnipotent₂ u') : u * u' = u' * u := by
  obtain ⟨x, b, e1, e2⟩ := h
  obtain ⟨x', b', e3, e4⟩ := h'
  refine Prod.ext (Prod.ext ?_ (Subsingleton.elim _ _)) ?_
  · show u.1.1 * u'.1.1 = u'.1.1 * u.1.1
    rw [e1, e3, tr_add, tr_add, add_comm]
  · show u.2 * u'.2 = u'.2 * u.2
    rw [e2, e4, nn_add, nn_add, add_comm]
theorem rat_nn {δ : GL (Fin 2) F} (h : IsUpperUnipotent₂ (rationalToAdelicGL₄ F (Fin 2) δ)) : ∃ β, δ = nn β := by
  obtain ⟨x, b, e1, e2⟩ := h
  let w₀ : RP F := ⟨Classical.arbitrary (InfinitePlace F), IsTotallyReal.isReal _⟩
  have e : re2 δ w₀ = nn (x w₀) := congrFun e1 w₀
  have ent : ∀ i j, reE w₀ (δ.val i j) = (nn (x w₀) : GL (Fin 2) ℝ).val i j := fun i j => by rw [← e]; rfl
  have h0 := ent 0 0
  have h1 := ent 1 1
  have h2 := ent 1 0
  simp only [nn_val] at h0 h1 h2
  simp at h0 h1 h2
  have inj := (reE w₀).injective
  have c0 : δ.val 0 0 = 1 := inj (by simpa using h0)
  have c1 : δ.val 1 1 = 1 := inj (by simpa using h1)
  have c2 : δ.val 1 0 = 0 := inj (by simpa using h2)
  refine ⟨δ.val 0 1, Units.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nn_val, c0, c1, c2]
theorem continuous_fourierTerm_unipotent {t : Fˣ} {G : GK F 2} (hG : HasPositiveDeterminants (re2 (dd t 1) * G.1.1)) {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F)))
    (hi : ∀ u ∈ K, ∀ g, a (g * u) = a g) {X : Type} [TopologicalSpace X] {p : X → GK F 2} (hp : Continuous p) (hU : ∀ x, IsUpperUnipotent₂ (p x))
    (ξ : F) : Continuous fun x => Tm a (dd t 1) G ξ (p x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have Hc : Continuous fun x => ι (dd t 1) * (p x).2 * G.2 := (continuous_const.mul (continuous_snd.comp hp)).mul continuous_const
  have Vc : Continuous fun x => re2 (dd t 1) * (p x).1.1 * G.1.1 :=
    (continuous_const.mul ((continuous_fst.comp continuous_fst).comp hp)).mul continuous_const
  have hV : HasPositiveDeterminants (re2 (dd t 1) * (p x₀).1.1 * G.1.1) := by
    obtain ⟨y, b, e1, e2⟩ := hU x₀
    rw [e1]; exact hasPositiveDeterminants_diagonal_translation hG y
  have e := Hc.continuousAt.eventually (a_loc hK hi (ι (dd t 1) * (p x₀).2 * G.2))
  have base : ContinuousAt (fun x => a (ι (dd t 1) * (p x₀).2 * G.2) ξ * ee ξ (act (re2 (dd t 1) * (p x).1.1 * G.1.1) i0)) x₀ :=
    continuousAt_const.mul ((continuous_traceExp ξ).continuousAt.comp (ContinuousAt.comp (f := fun x => re2 (dd t 1) * (p x).1.1 * G.1.1) (cont_act hV) Vc.continuousAt))
  refine base.congr ?_
  filter_upwards [e] with x hx
  simp only [Tm, hx]
theorem exists_summable_bound_Tm_on_compact (hS : FourierSeriesBasicProperties) (ha : IsParallelWeightModularForm k a) {t : Fˣ} {G : GK F 2} (hG : HasPositiveDeterminants (re2 (dd t 1) * G.1.1)) {K : Subgroup (FiniteAdelicGL2₂ F)}
    (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) (hi : ∀ u ∈ K, ∀ g, a (g * u) = a g) {X : Type} [TopologicalSpace X] {p : X → GK F 2}
    (hp : Continuous p) (hU : ∀ x, IsUpperUnipotent₂ (p x)) {C : Set X} (hC : IsCompact C) :
    ∃ b : F → ℝ, Summable b ∧ ∀ ξ, ∀ x ∈ C, ‖Tm a (dd t 1) G ξ (p x)‖ ≤ b ξ := by
  have Hc : Continuous fun x => ι (dd t 1) * (p x).2 * G.2 := (continuous_const.mul (continuous_snd.comp hp)).mul continuous_const
  obtain ⟨s, -, hs⟩ := hC.elim_nhds_subcover (fun x₀ => {x | a (ι (dd t 1) * (p x).2 * G.2) = a (ι (dd t 1) * (p x₀).2 * G.2)})
    (fun x₀ _ => Hc.continuousAt.eventually (a_loc hK hi _))
  set z₀ : Pt F := act (re2 (dd t 1) * G.1.1) i0 with hz₀
  have hz : Up z₀ := up_act hG up_i0
  refine ⟨fun ξ => ∑ x₀ ∈ s, ‖a (ι (dd t 1) * (p x₀).2 * G.2) ξ * ee ξ z₀‖,
    summable_sum fun x₀ _ => (hS F).1 _ z₀ (ha.1 _) hz, fun ξ x hx => ?_⟩
  obtain ⟨x₀, hx₀, hxx⟩ : ∃ x₀ ∈ s, a (ι (dd t 1) * (p x).2 * G.2) = a (ι (dd t 1) * (p x₀).2 * G.2) := by
    have := hs hx
    simpa using this
  obtain ⟨y, b, e1, e2⟩ := hU x
  have : ‖Tm a (dd t 1) G ξ (p x)‖ = ‖a (ι (dd t 1) * (p x₀).2 * G.2) ξ * ee ξ z₀‖ := by
    simp only [Tm, hxx, norm_mul]
    rw [e1, diagonal_mul_translation_mul_eq hG, act_mul (hasPositiveDeterminants_translation _) hG up_i0, act_tr, norm_traceExp_add_real]
  rw [this]
  exact Finset.single_le_sum (f := fun x₀ => ‖a (ι (dd t 1) * (p x₀).2 * G.2) ξ * ee ξ z₀‖) (fun _ _ => norm_nonneg _) hx₀
theorem integral_ph_radical_eq_zero (hS : FourierSeriesBasicProperties) {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) (ha : IsParallelWeightModularForm k a) (hi : ∀ u ∈ K, ∀ g, a (g * u) = a g)
    (h0 : ∀ g, a g 0 = 0) {wt : Fin 2 → ℤ} (hw : wt 1 < wt 0) (ν : Measure ((adelicUnipotentRadical F (Fin 2) wt).subgroupOf (G1 F (Fin 2))))
    (E : Set ((adelicUnipotentRadical F (Fin 2) wt).subgroupOf (G1 F (Fin 2))))
    (hq : SymplecticTransfer.IsQ (Γ1 F (Fin 2)) ((adelicUnipotentRadical F (Fin 2) wt).subgroupOf (G1 F (Fin 2))) ν E) (g : G1 F (Fin 2)) :
    ∫ u in E, res1 (ph k a) (u.1 * g) ∂ν = 0 := by
  obtain ⟨hν, hE, h1, C, hC, hEC⟩ := hq
  set U := (adelicUnipotentRadical F (Fin 2) wt).subgroupOf (G1 F (Fin 2)) with hUdef
  have hU : ∀ u : U, IsUpperUnipotent₂ u.1.1 := fun u => isUpperUnipotent_of_mem_radical hw (Subgroup.mem_subgroupOf.1 u.2)
  obtain ⟨t, ht⟩ : ∃ t : Fˣ, gm g.1.1.1 = dd t 1 := ⟨_, rfl⟩
  have hG : HasPositiveDeterminants (re2 (dd t 1) * g.1.1.1) := ht ▸ hasPositiveDeterminants_signCorrection_mul _
  have hmain : ∀ u : U, res1 (ph k a) (u.1 * g) = (∑' ξ, Tm a (dd t 1) g.1 ξ u.1.1) / jk k (re2 (dd t 1) * g.1.1.1) i0 :=
    fun u => ph_eq_tsum_Tm_div_jk hS ha hG (hU u)
  simp_rw [hmain]
  rw [integral_div]
  haveI := hν
  haveI : BorelSpace (G1 F (Fin 2)) := ⟨rfl⟩
  haveI := count_F (F := F)
  have hp : Continuous fun u : U => u.1.1 := continuous_subtype_val.comp continuous_subtype_val
  have hrat : ∀ v : ↥((Γ1 F (Fin 2)).subgroupOf U), ∃ δ, rationalToAdelicGL₄ F (Fin 2) δ = v.1.1.1 := fun v => by
    have h1 : v.1.1 ∈ (rationalToAdelicGL₄ F (Fin 2)).range.subgroupOf _ := Subgroup.mem_subgroupOf.1 v.2
    exact Subgroup.mem_subgroupOf.1 h1
  haveI : Countable ↥((Γ1 F (Fin 2)).subgroupOf U) := by
    haveI := count_GL (F := F)
    haveI : Countable (Set.range (rationalToAdelicGL₄ F (Fin 2))) := (Set.countable_range _).to_subtype
    refine Function.Injective.countable (f := fun v : ↥((Γ1 F (Fin 2)).subgroupOf U) =>
      (⟨v.1.1.1, hrat v⟩ : Set.range (rationalToAdelicGL₄ F (Fin 2)))) fun v v' h => ?_
    have h' : v.1.1.1 = v'.1.1.1 := congrArg (fun x : Set.range (rationalToAdelicGL₄ F (Fin 2)) => x.1) h
    exact Subtype.ext (Subtype.ext (Subtype.ext h'))
  obtain ⟨b', hb', hbd⟩ := exists_summable_bound_Tm_on_compact hS ha hG hK hi hp (fun u => hU u) hC
  rw [int_zero hE h1 (fun x y => Subtype.ext (Subtype.ext ((hU x).comm (hU y))))
    (fun ξ u => Tm a (dd t 1) g.1 ξ u.1.1) (fun ξ => continuous_fourierTerm_unipotent hG hK hi hp (fun u => hU u) ξ) ?_ hb' (fun ξ u hu => hbd ξ u (hEC hu)) ?_, zero_div]
  · intro ξ v u
    obtain ⟨δ, hδ⟩ := hrat v
    have hI : IsUpperUnipotent₂ (rationalToAdelicGL₄ F (Fin 2) δ) := hδ ▸ hU v.1
    obtain ⟨β, rfl⟩ := rat_nn hI
    show Tm a (dd t 1) g.1 ξ (v.1.1.1 * u.1.1) = _
    rw [← hδ]
    exact Tm_rational_translate hS ha hG (hU u) β ξ
  · intro ξ
    by_cases hξ : ξ = 0
    · left
      intro u
      simp [Tm, hξ, h0]
    · right
      obtain ⟨y, hy⟩ := Tm_real_translate_eq_neg (a := a) hG hξ
      have m1 : (((tr y, 1), 1) : GK F 2) ∈ G1 F (Fin 2) := Subgroup.subset_closure (by
        simp [abI, adelicDet, tr, GeneralLinearGroup.det, det_nn, ev])
      have m2 : (((tr y, 1), 1) : GK F 2) ∈ adelicUnipotentRadical F (Fin 2) wt := Subgroup.subset_closure
        ⟨fun w => rad_of_nn hw _, fun w => isEmptyElim w, rad_one wt⟩
      refine ⟨⟨⟨_, m1⟩, Subgroup.mem_subgroupOf.2 m2⟩, fun u => ?_⟩
      exact hy _ (hU u)
theorem adelicLift_cuspidal (hS : FourierSeriesBasicProperties) {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) (ha : IsParallelWeightModularForm k a) (hi : ∀ u ∈ K, ∀ g, a (g * u) = a g)
    (h0 : ∀ g, a g 0 = 0) : SymplecticTransfer.Cuspidal (Γ1 F (Fin 2)) (𝒩 F (Fin 2)) (res1 (ph k a)) := by
  rintro U ⟨c, ⟨b, hcb⟩, rfl⟩ ν E hq g
  have hc0 : c = 0 := by omega
  subst hc0
  exact integral_ph_radical_eq_zero hS hK ha hi h0 (by simp) ν E hq g
end SolubleTowers.AutomorphyCocycles
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SolubleTowers.AutomorphyCocycles
theorem out (hS : FourierSeriesBasicProperties) (hD : CuspFormBoundedFiniteDetermination) : Out := by
  intro F _ _ _ k K ω a hK hω ha h0
  obtain ⟨B, hB⟩ := ((hD F) k K ω hK hω).1 a ha
  have hM := ha.1
  exact ⟨ph k a, ⟨continuous_adelicLift hS hK hM ha.2.2.1, adelicLift_rational_invariant hM, adelicLift_central_smul ha, ⟨B, norm_adelicLift_le hM hB⟩, adelicLift_cuspidal hS hK hM ha.2.2.1 ha.2.1, adelicLift_ne_zero hS hM h0⟩,
    adelicLift_holomorphic hS hM, fun g z hz => cl_eq hM g hz, fun J _ c h hr g => lin hS hM c h hr g⟩
end SolubleTowers.H
end
end
