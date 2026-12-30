import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.TeichmullerLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.LocalField
section
noncomputable section
theorem SolubleTowers.H.soluble_image_lifting : SolubleTowers.H.GL2RepresentationLifting := by
  intro G _ p k _ _ _ red r hp hf hs hI
  exact SolubleTowers.TeichmullerLifts.core red (SolubleTowers.H.rd red) (fun z => dif_pos z.2) r hp hf hs hI
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.HilbertFourierSeries
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F]

theorem den_ne (g : GL (Fin 2) ℝ) {s : ℂ} (hs : 0 < s.im) : ((g.val 1 0 : ℝ) : ℂ) * s + (g.val 1 1 : ℝ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im, add_re, mul_re, sub_zero, zero_re] at him hre
  have c0 : g.val 1 0 = 0 := by
    rcases mul_eq_zero.1 him with h | h
    · exact h
    · exact absurd h hs.ne'
  have d0 : g.val 1 1 = 0 := by simpa [c0] using hre
  have := (Matrix.isUnits_det_units g).ne_zero
  exact this (by rw [det_fin_two, c0, d0]; simp)

theorem moebius_im₂ (g : GL (Fin 2) ℝ) {s : ℂ} (hs : 0 < s.im) :
    (moebiusAction₃ g s).im = g.val.det * s.im / normSq (((g.val 1 0 : ℝ) : ℂ) * s + (g.val 1 1 : ℝ)) := by
  have hn : normSq (((g.val 1 0 : ℝ) : ℂ) * s + (g.val 1 1 : ℝ)) ≠ 0 := normSq_eq_zero.not.2 (den_ne g hs)
  unfold moebiusAction₃
  rw [Complex.div_im, det_fin_two]
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, add_re, mul_re, sub_zero]
  field_simp
  ring

theorem realEmbedding_det_eq (γ : GL (Fin 2) F) (w : RP F) : (re2 γ w).val.det = reE w γ.val.det := by
  show ((reE w).mapMatrix γ.val).det = _
  rw [← RingHom.map_det]

theorem up_act {γ : GL (Fin 2) F} (h : Pos γ.val.det) {z : Pt F} (hz : Up z) : Up (act (re2 γ) z) := fun w => by
  show 0 < (moebiusAction₃ (re2 γ w) (z w)).im
  rw [moebius_im₂ _ (hz w), realEmbedding_det_eq]
  exact div_pos (mul_pos (h w) (hz w)) (normSq_pos.2 (den_ne _ (hz w)))

theorem weightFactor_ne_zero_of_det_pos {g : RP F → GL (Fin 2) ℝ} (k : ℕ) (h : ∀ w, 0 < (g w).val.det) {z : Pt F} (hz : Up z) : jk k g z ≠ 0 := by
  refine pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun w _ => div_ne_zero (den_ne _ (hz w)) ?_)
  exact_mod_cast (Real.sqrt_pos.2 (h w)).ne'

theorem norm_e1 (x : F) [IsTotallyReal F] : ‖e1 x‖ = 1 := by
  unfold e1 ee
  rw [Complex.norm_exp]
  have : (2 * (Real.pi : ℂ) * I * ∑ w, (reE w x : ℂ) * 1) = ((2 * Real.pi * ∑ w, reE w x : ℝ) : ℂ) * I := by
    push_cast; simp only [mul_one]; ring
  rw [this]; simp

theorem traceExp_add_realEmbedding (ξ : F) (x : F) (z : Pt F) : ee ξ (fun w => z w + (reE w x : ℝ)) = ee ξ z * e1 (ξ * x) := by
  unfold e1 ee
  rw [← Complex.exp_add]
  congr 1
  simp only [map_mul, mul_add, Finset.sum_add_distrib, mul_one, ofReal_mul]

theorem traceExp_mul_left (ξ u : F) (z : Pt F) : ee (ξ * u) z = ee ξ (fun w => (reE w u : ℝ) * z w) := by
  unfold ee
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [map_mul, ofReal_mul]; ring

section ser
variable [IsTotallyReal F]
theorem uniq (hS : FourierSeriesBasicProperties) {c c' : F → ℂ} (h : HasPolynomialGrowthCoeffs c) (h' : HasPolynomialGrowthCoeffs c') (e : ∀ z, Up z → ser c z = ser c' z) : c = c' :=
  (hS F).2.1 c c' h h' e
theorem summable_fourier_series (hS : FourierSeriesBasicProperties) {c : F → ℂ} (h : HasPolynomialGrowthCoeffs c) {z : Pt F} (hz : Up z) : Summable fun ξ => c ξ * ee ξ z :=
  ((hS F).1 c z h hz).of_norm

theorem gr_e1 {c : F → ℂ} (x : F) (h : HasPolynomialGrowthCoeffs c) : HasPolynomialGrowthCoeffs fun ξ => c ξ * e1 (ξ * x) := by
  obtain ⟨N, A, C, hN, hc⟩ := h
  refine ⟨N, A, C, hN, fun ξ => ⟨fun h0 => (hc ξ).1 (left_ne_zero_of_mul h0), ?_⟩⟩
  rw [norm_mul, norm_e1, mul_one]
  exact (hc ξ).2

theorem act_nn (x : F) (z : Pt F) : act (re2 (nn x)) z = fun w => z w + (reE w x : ℝ) := by
  funext w
  simp [act, moebiusAction₃, re2, nn]

theorem jk_re2_nn_eq_one (k : ℕ) (x : F) (z : Pt F) : jk k (re2 (nn x)) z = 1 := by
  simp [jk, jj, re2, nn, det_fin_two]

theorem pos_one : Pos (1 : F) := fun w => by simp

theorem nn_det (x : F) : (nn x).val.det = 1 := by simp [nn, det_fin_two]

theorem coefficient_unipotent_mul (hS : FourierSeriesBasicProperties) {k : ℕ} {a : FourierCoefficientFamily F} (ha : IsParallelWeightModularForm k a) (x : F) (g : FiniteAdelicGL2₂ F) (ξ : F) :
    a (ι (nn x) * g) ξ * e1 (ξ * x) = a g ξ := by
  have key : (fun ξ => a (ι (nn x) * g) ξ * e1 (ξ * x)) = a g := by
    refine uniq hS (gr_e1 x (ha.1 _)) (ha.1 _) fun z hz => ?_
    have h := ha.2 (nn x) (by rw [nn_det]; exact pos_one) g z hz
    rw [jk_re2_nn_eq_one, one_mul] at h
    rw [← h, act_nn]
    unfold ser
    refine tsum_congr fun ξ => ?_
    rw [traceExp_add_realEmbedding]; ring
  exact congrFun key ξ
theorem diagonal_one_det (u : Fˣ) : (dd u 1 : GL (Fin 2) F).val.det = u := by simp [dd, det_fin_two]

theorem act_diagonal_one_real (u : Fˣ) (z : Pt F) : act (re2 (dd u 1)) z = fun w => (reE w (u : F) : ℝ) * z w := by
  funext w
  simp [act, moebiusAction₃, re2, dd]

def rn (u : F) : ℝ := ∏ w, (√(reE w u))⁻¹

theorem weightFactor_diagonal_one_eq_pow (k : ℕ) (u : Fˣ) (z : Pt F) : jk k (re2 (dd u 1)) z = (rn (u : F) : ℂ) ^ k := by
  unfold jk rn
  congr 1
  rw [ofReal_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp [jj, re2, dd, det_fin_two]

theorem exists_den (u : F) : ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : F) * u) := by
  obtain ⟨y, y0, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic u)).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 y0, ?_⟩
  rcases Int.natAbs_eq y with e | e
  · have : ((y.natAbs : ℕ) : F) * u = y • u := by
      conv_rhs => rw [e]
      simp
    rwa [this]
  · have : ((y.natAbs : ℕ) : F) * u = -(y • u) := by
      conv_rhs => rw [e]
      simp
    rw [this]; exact h.neg

theorem pos_ne {x : F} (h : Pos x) : x ≠ 0 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  rintro rfl
  simpa using h ⟨w, IsTotallyReal.isReal w⟩

theorem gr_div {c : F → ℂ} {u : Fˣ} (hu : Pos (u : F)) (h : HasPolynomialGrowthCoeffs c) : HasPolynomialGrowthCoeffs fun η => c (η / u) := by
  obtain ⟨N, A, C, hN, hc⟩ := h
  obtain ⟨D, hD, hi⟩ := exists_den (u : F)
  have u0 : (u : F) ≠ 0 := u.ne_zero
  let B : ℝ := ∑ w : RP F, (reE w (u : F))⁻¹
  have hB : 0 ≤ B := Finset.sum_nonneg fun w _ => (inv_pos.2 (hu w)).le
  refine ⟨N * D, A, |C| * (1 + B) ^ A, by positivity, fun η => ⟨fun h0 => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hc _).1 h0
    refine ⟨?_, ?_⟩
    · rcases h1 with h1 | h1
      · left; simpa [u0] using h1
      · right; intro w
        have := mul_pos (h1 w) (hu w)
        rwa [← map_mul, div_mul_cancel₀ _ u0] at this
    · have := h2.mul hi
      have e : (N : F) * (η / u) * ((D : F) * u) = ((N * D : ℕ) : F) * η := by
        push_cast; field_simp
      rwa [e] at this
  · refine ((hc _).2).trans ?_
    have h1 : 0 ≤ 1 + ∑ w, |reE w (η / u)| := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h2 : 1 + ∑ w, |reE w (η / u)| ≤ (1 + B) * (1 + ∑ w, |reE w η|) := by
      have h3 : ∑ w, |reE w (η / u)| ≤ B * ∑ w, |reE w η| := by
        have hs : ∀ w, |reE w η| ≤ ∑ w, |reE w η| := fun w =>
          Finset.single_le_sum (f := fun w => |reE w η|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
        rw [show B = ∑ w : RP F, (reE w (u : F))⁻¹ from rfl, Finset.sum_mul]
        refine Finset.sum_le_sum fun w _ => ?_
        rw [map_div₀, abs_div, abs_of_pos (hu w), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hs w) (inv_pos.2 (hu w)).le
      have h4 : 0 ≤ ∑ w, |reE w η| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    calc C * (1 + ∑ w, |reE w (η / u)|) ^ A ≤ |C| * (1 + ∑ w, |reE w (η / u)|) ^ A :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg h1 _)
      _ ≤ |C| * ((1 + B) * (1 + ∑ w, |reE w η|)) ^ A :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 _) (abs_nonneg _)
      _ = _ := by rw [mul_pow]; ring

theorem gr_smul {c : F → ℂ} (t : ℂ) (h : HasPolynomialGrowthCoeffs c) : HasPolynomialGrowthCoeffs fun η => t * c η := by
  obtain ⟨N, A, C, hN, hc⟩ := h
  refine ⟨N, A, ‖t‖ * C, hN, fun ξ => ⟨fun h0 => (hc ξ).1 (right_ne_zero_of_mul h0), ?_⟩⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc ξ).2 (norm_nonneg _)

theorem coefficient_diagonal_mul (hS : FourierSeriesBasicProperties) {k : ℕ} {a : FourierCoefficientFamily F} (ha : IsParallelWeightModularForm k a) {u : Fˣ} (hu : Pos (u : F)) (g : FiniteAdelicGL2₂ F) (η : F) :
    a (ι (dd u 1) * g) η = (rn (u : F) : ℂ) ^ k * a g (η * u) := by
  have key : (fun η => a (ι (dd u 1) * g) (η / u)) = fun η => (rn (u : F) : ℂ) ^ k * a g η := by
    refine uniq hS (gr_div hu (ha.1 _)) (gr_smul _ (ha.1 _)) fun z hz => ?_
    have h := ha.2 (dd u 1) (by rw [diagonal_one_det]; exact hu) g z hz
    rw [weightFactor_diagonal_one_eq_pow, act_diagonal_one_real] at h
    have e2 : ser (fun η => (rn (u : F) : ℂ) ^ k * a g η) z = (rn (u : F) : ℂ) ^ k * ser (a g) z := by
      unfold ser
      rw [← tsum_mul_left]
      exact tsum_congr fun ξ => by ring
    rw [e2, ← h]
    unfold ser
    rw [← (Equiv.mulRight₀ (u : F) u.ne_zero).tsum_eq]
    refine tsum_congr fun ξ => ?_
    show a _ ((ξ * u) / u) * ee (ξ * u) z = _
    rw [mul_div_cancel_right₀ _ u.ne_zero, traceExp_mul_left]
  have := congrFun key (η * u)
  simpa [u.ne_zero] using this

theorem coefficient_eq_zero_of_det_one (hS : FourierSeriesBasicProperties) {k : ℕ} {a : FourierCoefficientFamily F} (ha : IsParallelWeightModularForm k a) {γ : GL (Fin 2) F} (hγ : γ.val.det = 1) {h : FiniteAdelicGL2₂ F} (h0 : a h = 0) :
    a (ι γ * h) = 0 := by
  have hd : (γ⁻¹).val.det = 1 := by
    have : (γ⁻¹).val.det * γ.val.det = 1 := by
      rw [← det_mul, ← Units.val_mul]; simp
    rwa [hγ, mul_one] at this
  rw [← h0]
  refine uniq hS (ha.1 _) (ha.1 _) fun z hz => ?_
  have e := ha.2 γ⁻¹ (by rw [hd]; exact pos_one) (ι γ * h) z hz
  rw [map_inv, inv_mul_cancel_left, h0] at e
  have hj : jk k (re2 γ⁻¹) z ≠ 0 := weightFactor_ne_zero_of_det_pos k (fun w => by rw [realEmbedding_det_eq, hd]; simp) hz
  have e0 : ser (0 : F → ℂ) (act (re2 γ⁻¹) z) = 0 := by simp [ser]
  have e1 : ser (0 : F → ℂ) z = 0 := by simp [ser]
  rw [e0] at e
  rw [h0, e1]
  exact (mul_eq_zero.1 e.symm).resolve_left hj
end ser
end SolubleTowers.HilbertFourierSeries
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.HilbertFourierSeries
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv toV)
open SolubleTowers.H
section mat
variable {A : Type} [CommRing A]
theorem nn_add (x y : A) : nn (x + y) = nn x * nn y := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [nn, add_comm]
theorem nn_zero : nn (0 : A) = 1 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [nn]
theorem diagonal_mul_diagonal_eq (a b c d : Aˣ) : dd a b * dd c d = dd (a * c) (b * d) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [dd]
theorem diagonal_one_mul_unipotent (c : Aˣ) (t : A) : dd c 1 * nn t = nn (c * t) * dd c 1 := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [dd, nn]
end mat
variable {F : Type} [Field F] [NumberField F]
def concentratedAdele (v : RamanujanSelberg.Pl F) (s : Fv F v) : FiniteAdeles₄ F := upd v 0 s
theorem ev_conc_self (v : RamanujanSelberg.Pl F) (s) : ev v (concentratedAdele v s) = s := ev_update_self ..
theorem ev_conc_of_ne {v w : RamanujanSelberg.Pl F} (h : w ≠ v) (s) : ev w (concentratedAdele v s) = 0 := by
  rw [concentratedAdele, ev_update_ne h]; simp
theorem conc_map_add (v : RamanujanSelberg.Pl F) (s t) : concentratedAdele v (s + t) = concentratedAdele v s + concentratedAdele v t := ext_ev fun w => by
  by_cases h : w = v
  · subst h; simp [ev_conc_self]
  · simp [ev_conc_of_ne h]
theorem conc_map_sub (v : RamanujanSelberg.Pl F) (s t) : concentratedAdele v (s - t) = concentratedAdele v s - concentratedAdele v t := ext_ev fun w => by
  by_cases h : w = v
  · subst h; simp [ev_conc_self]
  · simp [ev_conc_of_ne h]
theorem conc_map_zero (v : RamanujanSelberg.Pl F) : concentratedAdele v 0 = 0 := ext_ev fun w => by
  by_cases h : w = v
  · subst h; simp [ev_conc_self]
  · simp [ev_conc_of_ne h]
theorem mul_conc_eq_conc_ev_mul (v : RamanujanSelberg.Pl F) (x : FiniteAdeles₄ F) (s) : x * concentratedAdele v s = concentratedAdele v (ev v x * s) := ext_ev fun w => by
  by_cases h : w = v
  · subst h; simp [ev_conc_self]
  · simp [ev_conc_of_ne h]
theorem adele_update_one (v : RamanujanSelberg.Pl F) : upd v (1 : FiniteAdeles₄ F) 1 = 1 := ext_ev fun w => by
  by_cases h : w = v
  · subst h; simp [ev_update_self]
  · simp [ev_update_ne h]
theorem adele_update_zero (v : RamanujanSelberg.Pl F) : upd v (0 : FiniteAdeles₄ F) 0 = 0 := ext_ev fun w => by
  by_cases h : w = v
  · subst h; simp [ev_update_self]
  · simp [ev_update_ne h]
theorem jf_val_apply_eq_upd (v : RamanujanSelberg.Pl F) (h : GLv (Fin 2) v) (i j) : (localToFiniteAdelicGL2₂ v h).val i j = upd v ((1 : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)) i j) (h.val i j) := rfl
theorem jf_nn_eq_nn_conc (v : RamanujanSelberg.Pl F) (s : Fv F v) : localToFiniteAdelicGL2₂ v (nn s) = nn (concentratedAdele v s) := by
  apply Units.ext; ext i j
  rw [jf_val_apply_eq_upd]
  fin_cases i <;> fin_cases j <;> simp [nn, concentratedAdele, adele_update_one, adele_update_zero]
theorem localIdele_val (v : RamanujanSelberg.Pl F) (x : (Fv F v)ˣ) : (at1 v x).val = upd v 1 x.val := rfl
theorem localEmbedding_diagonal (v : RamanujanSelberg.Pl F) (a d : (Fv F v)ˣ) : localToFiniteAdelicGL2₂ v (dd a d) = dd (at1 v a) (at1 v d) := by
  apply Units.ext; ext i j
  rw [jf_val_apply_eq_upd]
  fin_cases i <;> fin_cases j <;> simp [dd, localIdele_val, adele_update_zero]
theorem localIdele_one (v : RamanujanSelberg.Pl F) : at1 v 1 = 1 := Units.ext (by rw [localIdele_val]; exact adele_update_one v)
theorem component_localIdele_val (v : RamanujanSelberg.Pl F) (x) : ev v (at1 v x).val = x.val := by rw [localIdele_val, ev_update_self]
theorem component_localIdele_val_of_ne {v w : RamanujanSelberg.Pl F} (h : w ≠ v) (x) : ev w (at1 v x).val = 1 := by rw [localIdele_val, ev_update_ne h]; simp
theorem adelicGL2_ext {g g' : FiniteAdelicGL2₂ F} (h : ∀ w, GeneralLinearGroup.map (ev w) g = GeneralLinearGroup.map (ev w) g') : g = g' := by
  refine Units.ext (Matrix.ext fun i j => ext_ev fun w => ?_)
  exact congrArg (fun m : GL (Fin 2) (Fv F w) => m.val i j) (h w)
theorem map_component_localEmbedding (v : RamanujanSelberg.Pl F) (h : GLv (Fin 2) v) : GeneralLinearGroup.map (ev v) (localToFiniteAdelicGL2₂ v h) = h := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show ev v ((localToFiniteAdelicGL2₂ v h).val i j) = _
  rw [jf_val_apply_eq_upd, ev_update_self]
theorem map_component_localEmbedding_of_ne {v w : RamanujanSelberg.Pl F} (hw : w ≠ v) (h : GLv (Fin 2) v) : GeneralLinearGroup.map (ev w) (localToFiniteAdelicGL2₂ v h) = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show ev w ((localToFiniteAdelicGL2₂ v h).val i j) = _
  rw [jf_val_apply_eq_upd, ev_update_ne hw]
  fin_cases i <;> fin_cases j <;> simp
theorem localEmbedding_comm_of_component_one (v : RamanujanSelberg.Pl F) (h : GLv (Fin 2) v) {u : FiniteAdelicGL2₂ F} (hu : GeneralLinearGroup.map (ev v) u = 1) : localToFiniteAdelicGL2₂ v h * u = u * localToFiniteAdelicGL2₂ v h := by
  refine adelicGL2_ext fun w => ?_
  by_cases e : w = v
  · subst e; simp [map_mul, map_component_localEmbedding, hu]
  · simp [map_mul, map_component_localEmbedding_of_ne e]
theorem jf_mul_jf_comm_of_ne {v v' : RamanujanSelberg.Pl F} (e : v ≠ v') (h : GLv (Fin 2) v) (h' : GLv (Fin 2) v') : localToFiniteAdelicGL2₂ v h * localToFiniteAdelicGL2₂ v' h' = localToFiniteAdelicGL2₂ v' h' * localToFiniteAdelicGL2₂ v h :=
  localEmbedding_comm_of_component_one v h (map_component_localEmbedding_of_ne e h')
section tr
variable [IsTotallyReal F]
theorem emb_bij : Function.Bijective fun w : RP F => (w.1.embedding : F →+* ℂ) := by
  constructor
  · intro w w' h
    refine Subtype.ext ?_
    have := congrArg InfinitePlace.mk h
    simpa using this
  · intro φ
    have hw : (InfinitePlace.mk φ).IsReal := IsTotallyReal.isReal _
    exact ⟨⟨_, hw⟩, InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hw)⟩
theorem re_coe (w : RP F) (a : F) : ((reE w a : ℝ) : ℂ) = w.1.embedding a :=
  InfinitePlace.embedding_of_isReal_apply w.2 a
theorem tr_eq (a : F) : ((Algebra.trace ℚ F a : ℚ) : ℝ) = ∑ w : RP F, reE w a := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (x := a)
  rw [← (RingHom.equivRatAlgHom F ℂ).sum_comp, ← (Equiv.ofBijective _ (emb_bij (F := F))).sum_comp] at h
  have h2 : (((Algebra.trace ℚ F a : ℚ) : ℝ) : ℂ) = ((∑ w : RP F, reE w a : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [re_coe]
    simpa using h
  exact_mod_cast h2
theorem tr_int (o : 𝓞 F) : ∃ n : ℤ, ∑ w : RP F, reE w (o : F) = n := by
  have h1 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ FractionalIdeal.dual ℤ ℚ 1 := FractionalIdeal.one_le_dual_one ℤ ℚ
  have h2 := (FractionalIdeal.mem_dual (I := (1 : FractionalIdeal (𝓞 F)⁰ F)) one_ne_zero).1 (h1 ((FractionalIdeal.mem_one_iff _).2 ⟨o, rfl⟩))
    1 (FractionalIdeal.one_mem_one _)
  obtain ⟨n, hn⟩ := h2
  refine ⟨n, ?_⟩
  rw [← tr_eq]
  have : Algebra.trace ℚ F ((o : F)) = (n : ℚ) := by
    simpa [Algebra.traceForm_apply] using hn.symm
  simp [this]
theorem e1_iff (x : F) : e1 x = 1 ↔ ∃ n : ℤ, ∑ w : RP F, reE w x = n := by
  have hp : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  unfold e1 ee
  rw [Complex.exp_eq_one_iff]
  simp only [mul_one]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (∑ w : RP F, (reE w x : ℂ)) = n := by
      have := mul_left_cancel₀ hp (hn.trans (mul_comm _ _))
      exact this
    exact_mod_cast this
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (∑ w : RP F, (reE w x : ℂ)) = n := by exact_mod_cast hn
    rw [this]; ring
theorem exists_z (v : RamanujanSelberg.Pl F) (hv : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) :
    ∃ z : F, (∀ p ∈ v.asIdeal, ∃ o : 𝓞 F, (o : F) = z * p) ∧ ¬ ∃ n : ℤ, ∑ w : RP F, reE w z = n := by
  by_contra hc
  push Not at hc
  let P : FractionalIdeal (𝓞 F)⁰ F := (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F)
  have P0 : P ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot
  have hle : P⁻¹ ≤ FractionalIdeal.dual ℤ ℚ 1 := by
    intro z hz
    have hz' : ∀ p ∈ v.asIdeal, ∃ o : 𝓞 F, (o : F) = z * p := fun p hp => by
      obtain ⟨o, e⟩ := (FractionalIdeal.mem_one_iff _).1 ((FractionalIdeal.mem_inv_iff P0).1 hz (p : F)
        (FractionalIdeal.mem_coeIdeal_of_mem _ hp))
      exact ⟨o, e⟩
    refine (FractionalIdeal.mem_dual (I := (1 : FractionalIdeal (𝓞 F)⁰ F)) one_ne_zero).2 fun u hu => ?_
    obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hu
    obtain ⟨n, hn⟩ := hc (z * (x : F)) fun p hp => by
      obtain ⟨o, e⟩ := hz' _ (v.asIdeal.mul_mem_left x hp)
      exact ⟨o, by rw [e]; push_cast; ring⟩
    refine ⟨n, ?_⟩
    have : ((Algebra.trace ℚ F (z * algebraMap (𝓞 F) F x) : ℚ) : ℝ) = ((n : ℚ) : ℝ) := by
      rw [tr_eq]; simpa using hn
    simpa using (Rat.cast_injective this).symm
  have d0 : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hD : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) = (FractionalIdeal.dual ℤ ℚ 1)⁻¹ := coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  have h3 : (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ ≤ P := by
    have : ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ * P) * P⁻¹ ≤ ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ * P) * FractionalIdeal.dual ℤ ℚ 1 :=
      FractionalIdeal.mul_le.2 fun i hi j hj => FractionalIdeal.mul_mem_mul hi (hle hj)
    rwa [mul_assoc, mul_inv_cancel₀ P0, mul_one, mul_right_comm, inv_mul_cancel₀ d0, one_mul] at this
  rw [← hD] at h3
  exact hv ((FractionalIdeal.coeIdeal_le_coeIdeal F).1 h3)
end tr
end SolubleTowers.HilbertFourierSeries
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.HilbertFourierSeries
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv toV)
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F]

theorem mem_maximalCompact_of_norm_le_one {v : RamanujanSelberg.Pl F} {k : GLv (Fin 2) v} (h1 : ∀ i j, ‖k.val i j‖ ≤ 1) (h2 : ∀ i j, ‖(k⁻¹).val i j‖ ≤ 1) : k ∈ RamanujanSelberg.KO v 2 := by
  obtain ⟨k', e⟩ := (GT.Loc.mem_K k).1 (SymplecticTransfer.mem_integralGLSubgroup.2 ⟨h1, h2⟩)
  exact ⟨k', e⟩
theorem unipotent_mem_maximalCompact {v : RamanujanSelberg.Pl F} {s : Fv F v} (h : ‖s‖ ≤ 1) : (nn s : GLv (Fin 2) v) ∈ RamanujanSelberg.KO v 2 := by
  refine mem_maximalCompact_of_norm_le_one (fun i j => ?_) (fun i j => ?_)
  · fin_cases i <;> fin_cases j <;> simp [nn, h]
  · show ‖(!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) (Fv F v)) i j‖ ≤ 1
    fin_cases i <;> fin_cases j <;> simp [h]
theorem diagonal_mem_maximalCompact_of_norm_one {v : RamanujanSelberg.Pl F} {a d : (Fv F v)ˣ} (h : ‖a.val‖ = 1) (h' : ‖d.val‖ = 1) : (dd a d : GLv (Fin 2) v) ∈ RamanujanSelberg.KO v 2 := by
  refine mem_maximalCompact_of_norm_le_one (fun i j => ?_) (fun i j => ?_)
  · fin_cases i <;> fin_cases j <;> simp [dd, h, h']
  · show ‖(!![↑a⁻¹, 0; 0, ↑d⁻¹] : Matrix (Fin 2) (Fin 2) (Fv F v)) i j‖ ≤ 1
    fin_cases i <;> fin_cases j <;> simp [h, h']
theorem nn_neg {A : Type} [CommRing A] (t : A) : nn (-t) = (nn t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← nn_add, neg_add_cancel, nn_zero])
theorem iota_nn (x : F) : ι (nn x) = nn (algebraMap F (FiniteAdeles₄ F) x) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ι, nn]
theorem nn_cont : Continuous (nn : FiniteAdeles₄ F → FiniteAdelicGL2₂ F) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [nn] <;> fun_prop
  · show Continuous fun e : FiniteAdeles₄ F => (!![1, -e; 0, 1] : Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F))
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
theorem int_of_norm {x : F} (h : ∀ v : RamanujanSelberg.Pl F, ‖toV v x‖ ≤ 1) : ∃ o : 𝓞 F, (o : F) = x := by
  have := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F x fun v => by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (SymplecticTransfer.mem_int_iff _).2 (h v)
  obtain ⟨o, e⟩ := this
  exact ⟨o, e⟩
theorem nn_conc_mem_of_norm_le_one {S : Finset (RamanujanSelberg.Pl F)} {K : Subgroup (FiniteAdelicGL2₂ F)} (hL : Lev S K) {v : RamanujanSelberg.Pl F} (hv : v ∉ S) {s : Fv F v} (hs : ‖s‖ ≤ 1) :
    nn (concentratedAdele v s) ∈ K := by
  rw [← jf_nn_eq_nn_conc]; exact (hL.2 v hv).1 _ (unipotent_mem_maximalCompact hs)
theorem approx {K : Subgroup (FiniteAdelicGL2₂ F)} (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) (c : (FiniteAdeles₄ F)ˣ) {A : FiniteAdeles₄ F} (hA : A ∈ IntegralFiniteAdeles₃ F) (v : RamanujanSelberg.Pl F) {r : ℝ} (hr : 0 < r) :
    ∃ o : 𝓞 F, nn (c⁻¹.val * (A - algebraMap F (FiniteAdeles₄ F) o)) ∈ K ∧ ‖ev v A - toV v (o : F)‖ ≤ r := by
  have h1 : IsOpen {x : FiniteAdeles₄ F | ‖ev v A - ev v x‖ ≤ r} :=
    (SymplecticTransfer.isClopen_ball v r hr.ne').isOpen.preimage (continuous_const.sub (ev_cont v))
  have h2 : IsOpen {x : FiniteAdeles₄ F | nn (c⁻¹.val * (A - x)) ∈ K} :=
    hK.preimage (nn_cont.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  obtain ⟨x, hx⟩ := strongApproximation_finiteAdeles.exists_mem_open ((isOpen_integralFiniteAdeles₄.inter h1).inter h2) ⟨A, ⟨hA, by simpa using hr.le⟩, by
    simp [nn_zero, K.one_mem]⟩
  obtain ⟨o, rfl⟩ := int_of_norm (x := x) fun w => hx.1.1 w
  exact ⟨o, hx.2, hx.1.2⟩
theorem nrm_inv (c : (FiniteAdeles₄ F)ˣ) (v : RamanujanSelberg.Pl F) : ‖ev v c⁻¹.val‖ = ‖ev v c.val‖⁻¹ :=
  eq_inv_of_mul_eq_one_right (nrm_mul_inv c v)
theorem nrm_pos (c : (FiniteAdeles₄ F)ˣ) (v : RamanujanSelberg.Pl F) : 0 < ‖ev v c.val‖ := by
  have := nrm_mul_inv c v
  rcases (norm_nonneg (ev v c.val)).lt_or_eq with h | h
  · exact h
  · rw [← h] at this; simp at this
section
variable [IsTotallyReal F]
theorem z_off {v w : RamanujanSelberg.Pl F} (h : w ≠ v) {z : F} (hz : ∀ p ∈ v.asIdeal, ∃ o : 𝓞 F, (o : F) = z * p) : ‖toV w z‖ ≤ 1 := by
  obtain ⟨p, hp, hw⟩ : ∃ p ∈ v.asIdeal, p ∉ w.asIdeal := by
    by_contra hc
    push Not at hc
    exact h (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hc).symm)
  have h1 : ‖toV w (p : F)‖ = 1 :=
    le_antisymm (SymplecticTransfer.norm_toCompletion_integer_le_one p) (not_lt.1 ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ p).not.2 hw))
  obtain ⟨o, e⟩ := hz p hp
  have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) o
  rwa [e, map_mul, norm_mul, h1, mul_one] at this
theorem z_at {v : RamanujanSelberg.Pl F} {z : F} (hz : ∀ p ∈ v.asIdeal, ∃ o : 𝓞 F, (o : F) = z * p) : ‖toV v z‖ ≤ q v := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  have h1 : ‖toV v (π : F)‖ = (SymplecticTransfer.qv v)⁻¹ := by
    have : Valued.v (toV v (π : F)) = WithZero.exp (-1 : ℤ) := by
      have e := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := F) v (π : F)
      refine e.trans ?_
      rw [show ((π : F)) = algebraMap (𝓞 F) F π from rfl, HeightOneSpectrum.valuation_of_algebraMap]
      exact hπ
    simpa [_root_.zpow_neg] using SymplecticTransfer.norm_of_val v this
  have hp : π ∈ v.asIdeal := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ π).1 (by
    rw [h1]; exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v))
  obtain ⟨o, e⟩ := hz π hp
  have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) o
  rw [e, map_mul, norm_mul, h1] at this
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have : ‖toV v z‖ * (SymplecticTransfer.qv v)⁻¹ * SymplecticTransfer.qv v ≤ 1 * SymplecticTransfer.qv v := mul_le_mul_of_nonneg_right this q0.le
  rwa [mul_assoc, inv_mul_cancel₀ q0.ne', mul_one, one_mul] at this
theorem exists_x {S : Finset (RamanujanSelberg.Pl F)} {K : Subgroup (FiniteAdelicGL2₂ F)} (hL : Lev S K) {v : RamanujanSelberg.Pl F} (hv : v ∉ S)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (c : (FiniteAdeles₄ F)ˣ) :
    ∃ x : F, e1 x ≠ 1 ∧ ‖toV v x‖ ≤ q v ∧ nn (c⁻¹.val * (algebraMap F (FiniteAdeles₄ F) x - concentratedAdele v (toV v x))) ∈ K := by
  obtain ⟨z, hz, hn⟩ := exists_z v hd
  let A : FiniteAdeles₄ F := algebraMap F (FiniteAdeles₄ F) z - concentratedAdele v (toV v z)
  have hevA : ev v A = 0 := by simp [A, ev_conc_self, ev_alg]
  have hA : A ∈ IntegralFiniteAdeles₃ F := fun w => by
    by_cases h : w = v
    · subst h; rw [show _ = ev w A from rfl, hevA]; simp
    · show ‖ev w A‖ ≤ 1
      simp only [A, map_sub, ev_conc_of_ne h, sub_zero, ev_alg]
      exact z_off h hz
  obtain ⟨o, h1, h2⟩ := approx hL.1 c hA v (nrm_pos c v)
  rw [hevA, zero_sub, norm_neg] at h2
  refine ⟨z - o, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨n, hn'⟩ := (e1_iff _).1 e
    obtain ⟨m, hm⟩ := tr_int o
    refine hn ⟨n + m, ?_⟩
    have : ∑ w : RP F, reE w (z - o) = ∑ w : RP F, reE w z - ∑ w : RP F, reE w (o : F) := by
      simp [Finset.sum_sub_distrib]
    push_cast
    linarith
  · rw [map_sub]
    exact SymplecticTransfer.norm_sub_le_of_le_local (z_at hz) ((SymplecticTransfer.norm_toCompletion_integer_le_one o).trans (SymplecticTransfer.one_lt_residueCard₇ v).le)
  · have e : c⁻¹.val * (algebraMap F (FiniteAdeles₄ F) (z - o) - concentratedAdele v (toV v (z - o))) =
        c⁻¹.val * (A - algebraMap F (FiniteAdeles₄ F) o) + concentratedAdele v (ev v c⁻¹.val * toV v (o : F)) := by
      rw [← mul_conc_eq_conc_ev_mul, ← mul_add, map_sub, map_sub, conc_map_sub]
      simp only [A]
      ring
    rw [e, nn_add]
    refine K.mul_mem h1 (nn_conc_mem_of_norm_le_one hL hv ?_)
    rw [norm_mul, nrm_inv]
    exact inv_mul_le_one_of_le₀ h2 (nrm_pos c v).le
end
end SolubleTowers.HilbertFourierSeries
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.HilbertFourierSeries
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv toV)
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F]
instance qfin (v : RamanujanSelberg.Pl F) : Fintype (𝓞 F ⧸ v.asIdeal) :=
  @Fintype.ofFinite _ (v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot)
def GG (y : (FiniteAdeles₄ F)ˣ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (β : 𝓞 F) : FiniteAdelicGL2₂ F :=
  nn (y.val * concentratedAdele v (toV v (β : F))) * dd (y * at1 v ϖ) 1
theorem diagonal_mul_heckeCoset_eq (y : (FiniteAdeles₄ F)ˣ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (β : 𝓞 F) :
    dd y 1 * localToFiniteAdelicGL2₂ v (nn (algebraMap (𝓞 F) (Fv F v) β) * dd ϖ 1) = GG y v ϖ β := by
  rw [map_mul, jf_nn_eq_nn_conc, localEmbedding_diagonal, localIdele_one, ← mul_assoc, diagonal_one_mul_unipotent, mul_assoc, diagonal_mul_diagonal_eq, mul_one, GG]
  rfl
theorem GG_zero_eq_dd (y : (FiniteAdeles₄ F)ˣ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) : GG y v ϖ 0 = dd (y * at1 v ϖ) 1 := by
  simp [GG, conc_map_zero, nn_zero]
theorem nn_comm {A : Type} [CommRing A] (x y : A) : nn x * nn y = nn y * nn x := by
  rw [← nn_add, ← nn_add, add_comm]
theorem nn_mul_GG_eq_GG_mul_nn (y : (FiniteAdeles₄ F)ˣ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (β : 𝓞 F) (T : FiniteAdeles₄ F) :
    nn T * GG y v ϖ β = GG y v ϖ β * nn ((y * at1 v ϖ)⁻¹.val * T) := by
  rw [GG, ← mul_assoc, nn_comm, mul_assoc, mul_assoc, diagonal_one_mul_unipotent, Units.mul_inv_cancel_left]
theorem GG_add_eq_nn_mul (y : (FiniteAdeles₄ F)ˣ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (β β₀ : 𝓞 F) :
    GG y v ϖ (β + β₀) = nn (y.val * concentratedAdele v (toV v (β₀ : F))) * GG y v ϖ β := by
  have e : ((β + β₀ : 𝓞 F) : F) = (β : F) + (β₀ : F) := rfl
  rw [GG, GG, e, map_add, conc_map_add, mul_add, nn_add, nn_comm, mul_assoc]
section
variable [IsTotallyReal F] {k : ℕ} {S : Finset (RamanujanSelberg.Pl F)} {K : Subgroup (FiniteAdelicGL2₂ F)} {ω : (FiniteAdeles₄ F)ˣ →* ℂˣ} {a : FourierCoefficientFamily F}
theorem shift (hS : FourierSeriesBasicProperties) (hC : IsHilbertCuspForm k K ω a) (y : (FiniteAdeles₄ F)ˣ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (β β₀ : 𝓞 F) (x : F)
    (h : nn ((y * at1 v ϖ)⁻¹.val * (y.val * concentratedAdele v (toV v (β₀ : F)) - algebraMap F (FiniteAdeles₄ F) x)) ∈ K) :
    a (GG y v ϖ (β + β₀)) 1 * e1 x = a (GG y v ϖ β) 1 := by
  have e : GG y v ϖ (β + β₀) = ι (nn x) * GG y v ϖ β * nn ((y * at1 v ϖ)⁻¹.val * (y.val * concentratedAdele v (toV v (β₀ : F)) - algebraMap F (FiniteAdeles₄ F) x)) := by
    rw [mul_assoc, ← nn_mul_GG_eq_GG_mul_nn, GG_add_eq_nn_mul, iota_nn, ← mul_assoc, ← nn_add]
    congr 2
    ring
  rw [e, hC.2.2.1 _ h]
  simpa using coefficient_unipotent_mul hS hC.1 x (GG y v ϖ β) 1
theorem inv_val_at (v : RamanujanSelberg.Pl F) (x : (Fv F v)ˣ) : ev v (at1 v x)⁻¹.val = (x⁻¹).val := by
  show ev v (upd v 1 x⁻¹.val) = _
  rw [ev_update_self]
theorem nrm_unif {v : RamanujanSelberg.Pl F} {ϖ : (Fv F v)ˣ} (hϖ : Unif v ϖ) : ‖ϖ.val‖ = (SymplecticTransfer.qv v)⁻¹ := by
  have := SymplecticTransfer.norm_of_val v hϖ
  simpa [_root_.zpow_neg] using this
theorem nrm_c (y : (FiniteAdeles₄ F)ˣ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) : ‖ev v (y * at1 v ϖ).val‖ = ‖ev v y.val‖ * ‖ϖ.val‖ := by
  rw [Units.val_mul, map_mul, component_localIdele_val, norm_mul]
theorem mem_c (hL : Lev S K) (y : (FiniteAdeles₄ F)ˣ) {v : RamanujanSelberg.Pl F} (hv : v ∉ S) {ϖ : (Fv F v)ˣ} (hϖ : Unif v ϖ) {t : Fv F v} (ht : ‖t‖ ≤ (SymplecticTransfer.qv v)⁻¹) :
    nn ((y * at1 v ϖ)⁻¹.val * (y.val * concentratedAdele v t)) ∈ K := by
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have y0 := nrm_pos y v
  rw [mul_conc_eq_conc_ev_mul, mul_conc_eq_conc_ev_mul]
  refine nn_conc_mem_of_norm_le_one hL hv ?_
  rw [norm_mul, norm_mul, nrm_inv, nrm_c, nrm_unif hϖ]
  have e : (‖ev v y.val‖ * (SymplecticTransfer.qv v)⁻¹)⁻¹ * (‖ev v y.val‖ * ‖t‖) = SymplecticTransfer.qv v * ‖t‖ := by field_simp
  rw [e]
  calc SymplecticTransfer.qv v * ‖t‖ ≤ SymplecticTransfer.qv v * (SymplecticTransfer.qv v)⁻¹ := mul_le_mul_of_nonneg_left ht q0.le
    _ = 1 := mul_inv_cancel₀ q0.ne'
theorem apply_GG_eq_of_sub_mem_asIdeal (hL : Lev S K) (hC : IsHilbertCuspForm k K ω a) (y : (FiniteAdeles₄ F)ˣ) {v : RamanujanSelberg.Pl F} (hv : v ∉ S) {ϖ : (Fv F v)ˣ} (hϖ : Unif v ϖ) {β β₁ : 𝓞 F}
    (h : β₁ - β ∈ v.asIdeal) : a (GG y v ϖ β₁) = a (GG y v ϖ β) := by
  have e : GG y v ϖ β₁ = GG y v ϖ (β + (β₁ - β)) := by congr 1; ring
  rw [e, GG_add_eq_nn_mul, nn_mul_GG_eq_GG_mul_nn, hC.2.2.1 _ (mem_c hL y hv hϖ ((SymplecticTransfer.norm_lt_one_iff _).1 ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ _).2 h)))]
theorem sum_int (hS : FourierSeriesBasicProperties) (hL : Lev S K) (hC : IsHilbertCuspForm k K ω a) (y : (FiniteAdeles₄ F)ˣ) {v : RamanujanSelberg.Pl F} (hy : ‖ev v y.val‖ ≤ 1) (ϖ : (Fv F v)ˣ) (β : 𝓞 F) :
    a (GG y v ϖ β) 1 = a (dd (y * at1 v ϖ) 1) 1 := by
  have hA : y.val * concentratedAdele v (toV v (β : F)) ∈ IntegralFiniteAdeles₃ F := fun w => by
    show ‖ev w (y.val * concentratedAdele v (toV v (β : F)))‖ ≤ 1
    by_cases h : w = v
    · subst h
      rw [map_mul, ev_conc_self, norm_mul]
      exact mul_le_one₀ hy (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one β)
    · rw [map_mul, ev_conc_of_ne h]; simp
  obtain ⟨o, h1, -⟩ := approx hL.1 (y * at1 v ϖ) hA v one_pos
  have := shift hS hC y v ϖ 0 β o h1
  rwa [zero_add, GG_zero_eq_dd, (e1_iff _).2 (tr_int o), mul_one] at this
theorem sum_big (hS : FourierSeriesBasicProperties) (hL : Lev S K) (hC : IsHilbertCuspForm k K ω a) (y : (FiniteAdeles₄ F)ˣ) {v : RamanujanSelberg.Pl F} (hv : v ∉ S) {ϖ : (Fv F v)ˣ} (hϖ : Unif v ϖ)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (hy : 1 < ‖ev v y.val‖) : ∑ b : 𝓞 F ⧸ v.asIdeal, a (GG y v ϖ b.out) 1 = 0 := by
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_x hL hv hd (y * at1 v ϖ)
  have y0 := nrm_pos y v
  have yq : q v ≤ ‖ev v y.val‖ := (SymplecticTransfer.one_lt_norm_iff _).1 hy
  have ys : ev v y.val ≠ 0 := norm_pos_iff.1 y0
  have hs : ‖(ev v y.val)⁻¹ * toV v x‖ ≤ 1 := by
    rw [norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hx2.trans yq) y0.le
  obtain ⟨β₀, hb⟩ := SymplecticTransfer.exists_int_approx hs one_pos
  have hb' := (SymplecticTransfer.norm_lt_one_iff _).1 hb
  have hm : nn ((y * at1 v ϖ)⁻¹.val * (y.val * concentratedAdele v (toV v (β₀ : F)) - algebraMap F (FiniteAdeles₄ F) x)) ∈ K := by
    have e0 : y.val * concentratedAdele v ((ev v y.val)⁻¹ * toV v x - toV v (β₀ : F)) = concentratedAdele v (toV v x) - y.val * concentratedAdele v (toV v (β₀ : F)) := by
      rw [conc_map_sub, mul_sub, mul_conc_eq_conc_ev_mul, mul_inv_cancel_left₀ ys]
    have e : (y * at1 v ϖ)⁻¹.val * (y.val * concentratedAdele v (toV v (β₀ : F)) - algebraMap F (FiniteAdeles₄ F) x) =
        -((y * at1 v ϖ)⁻¹.val * (y.val * concentratedAdele v ((ev v y.val)⁻¹ * toV v x - toV v (β₀ : F)))) +
        -((y * at1 v ϖ)⁻¹.val * (algebraMap F (FiniteAdeles₄ F) x - concentratedAdele v (toV v x))) := by
      rw [e0]; ring
    rw [e, nn_add, nn_neg, nn_neg]
    exact K.mul_mem (K.inv_mem (mem_c hL y hv hϖ hb')) (K.inv_mem hx3)
  let m : 𝓞 F ⧸ v.asIdeal := Ideal.Quotient.mk _ β₀
  let f : 𝓞 F ⧸ v.asIdeal → ℂ := fun b => a (GG y v ϖ b.out) 1
  have hf : ∀ b, f (b + m) * e1 x = f b := fun b => by
    have h1 : (b + m).out - (b.out + β₀) ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq]
      simp only [m, map_add, Ideal.Quotient.mk_out]
    have h2 := shift hS hC y v ϖ b.out β₀ x hm
    show a (GG y v ϖ (b + m).out) 1 * e1 x = a (GG y v ϖ b.out) 1
    rw [apply_GG_eq_of_sub_mem_asIdeal hL hC y hv hϖ h1, h2]
  have e2 : ∑ b, f (b + m) = ∑ b, f b := Equiv.sum_comp (Equiv.addRight m) f
  have e3 : (∑ b, f b) * e1 x = ∑ b, f b := by
    calc (∑ b, f b) * e1 x = (∑ b, f (b + m)) * e1 x := by rw [e2]
      _ = ∑ b, f (b + m) * e1 x := Finset.sum_mul ..
      _ = ∑ b, f b := Finset.sum_congr rfl fun b _ => hf b
  have e4 : (∑ b, f b) * (e1 x - 1) = 0 := by rw [mul_sub, e3, mul_one, sub_self]
  exact (mul_eq_zero.1 e4).resolve_right (sub_ne_zero.2 hx1)
theorem a_zero (hS : FourierSeriesBasicProperties) (hL : Lev S K) (hC : IsHilbertCuspForm k K ω a) (y : (FiniteAdeles₄ F)ˣ) {v : RamanujanSelberg.Pl F} (hv : v ∉ S)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) (hy : 1 < ‖ev v y.val‖) : a (dd y 1) 1 = 0 := by
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_x hL hv hd y
  have y0 := nrm_pos y v
  have yq : q v ≤ ‖ev v y.val‖ := (SymplecticTransfer.one_lt_norm_iff _).1 hy
  have hm : nn (y⁻¹.val * algebraMap F (FiniteAdeles₄ F) x) ∈ K := by
    have e : y⁻¹.val * algebraMap F (FiniteAdeles₄ F) x = y⁻¹.val * (algebraMap F (FiniteAdeles₄ F) x - concentratedAdele v (toV v x)) + concentratedAdele v (ev v y⁻¹.val * toV v x) := by
      rw [← mul_conc_eq_conc_ev_mul]; ring
    rw [e, nn_add]
    refine K.mul_mem hx3 (nn_conc_mem_of_norm_le_one hL hv ?_)
    rw [norm_mul, nrm_inv]
    exact inv_mul_le_one_of_le₀ (hx2.trans yq) y0.le
  have e : ι (nn x) * dd y 1 = dd y 1 * nn (y⁻¹.val * algebraMap F (FiniteAdeles₄ F) x) := by
    rw [iota_nn, diagonal_one_mul_unipotent, Units.mul_inv_cancel_left]
  have h := coefficient_unipotent_mul hS hC.1 x (dd y 1) 1
  rw [e, hC.2.2.1 _ hm, one_mul] at h
  have e4 : a (dd y 1) 1 * (e1 x - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  exact (mul_eq_zero.1 e4).resolve_right (sub_ne_zero.2 hx1)
theorem T2 (hC : IsHilbertCuspForm k K ω a) (y : (FiniteAdeles₄ F)ˣ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) :
    a (dd y 1 * localToFiniteAdelicGL2₂ v (dd 1 ϖ)) = (ω (at1 v ϖ) : ℂ) • a (dd (y * (at1 v ϖ)⁻¹) 1) := by
  have e : dd y 1 * localToFiniteAdelicGL2₂ v (dd 1 ϖ) = dd (at1 v ϖ) (at1 v ϖ) * dd (y * (at1 v ϖ)⁻¹) 1 := by
    rw [localEmbedding_diagonal, localIdele_one, diagonal_mul_diagonal_eq, diagonal_mul_diagonal_eq]
    congr 1
    · rw [mul_one, mul_comm y, ← mul_assoc, mul_inv_cancel, one_mul]
    · simp
  rw [e]
  exact hC.2.2.2 _ _
end
def HeckeCosetRepresentatives₄ (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) : Option (𝓞 F ⧸ v.asIdeal) → GLv (Fin 2) v
  | none => dd 1 ϖ
  | some b => nn (algebraMap (𝓞 F) (Fv F v) b.out) * dd ϖ 1
theorem TT_eq {H V : Type} [Group H] [AddCommMonoid V] (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (j : GLv (Fin 2) v →* H) (φ : H → V) (g : H) :
    TT v ϖ j φ g = ∑ i, φ (g * j (HeckeCosetRepresentatives₄ v ϖ i)) := by
  rw [SolubleTowers.H.TT, finsum_eq_sum_of_fintype, Fintype.sum_option, add_comm]
  rfl
def cc (k : ℕ) (v : RamanujanSelberg.Pl F) : ℂ := ((√(q v) : ℝ) : ℂ) ^ k / (q v : ℂ)
theorem Tk_eq_cc_mul_sum (k : ℕ) (v : RamanujanSelberg.Pl F) (ϖ : (Fv F v)ˣ) (a : FourierCoefficientFamily F) (g : FiniteAdelicGL2₂ F) (ξ : F) :
    NormalisedHeckeOperator₃ k v ϖ a g ξ = cc k v * ∑ i, a (g * localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i)) ξ := by
  simp only [SolubleTowers.H.NormalisedHeckeOperator₃, TT_eq, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, cc]
theorem ideleAbs_localIdele (v : RamanujanSelberg.Pl F) (x : (Fv F v)ˣ) : ab (at1 v x) = ‖x.val‖ := by
  unfold ab
  rw [finprod_eq_single _ v (fun w hw => by rw [component_localIdele_val_of_ne hw, norm_one]), component_localIdele_val]
theorem ab_eq (y : (FiniteAdeles₄ F)ˣ) : ab y = abF y := rfl
theorem ab_inv (y : (FiniteAdeles₄ F)ˣ) : ab y⁻¹ = (ab y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [ab_eq, ab_eq, ← finiteIdelicNorm_mul, inv_mul_cancel, finiteIdelicNorm_one]
theorem q_card (v : RamanujanSelberg.Pl F) : ((Fintype.card (𝓞 F ⧸ v.asIdeal) : ℕ) : ℂ) = (q v : ℂ) := by
  have := SymplecticTransfer.residueCard_eq_card_quotient₂ v
  rw [Nat.card_eq_fintype_card] at this
  exact_mod_cast this.symm
section
variable [IsTotallyReal F] {k : ℕ} {S : Finset (RamanujanSelberg.Pl F)} {K : Subgroup (FiniteAdelicGL2₂ F)} {ω : (FiniteAdeles₄ F)ˣ →* ℂˣ} {a : FourierCoefficientFamily F}
theorem AA_Tk_eq_ite_add (hS : FourierSeriesBasicProperties) (hL : Lev S K) (hC : IsHilbertCuspForm k K ω a) (y : (FiniteAdeles₄ F)ˣ) {v : RamanujanSelberg.Pl F} (hv : v ∉ S) {ϖ : (Fv F v)ˣ} (hϖ : Unif v ϖ)
    (hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal) :
    AA k (NormalisedHeckeOperator₃ k v ϖ a) y = (if ‖ev v y.val‖ ≤ 1 then AA k a (y * at1 v ϖ) else 0) +
      (q v : ℂ) ^ k / (q v : ℂ) * ω (at1 v ϖ) * AA k a (y * (at1 v ϖ)⁻¹) := by
  have q0 : 0 < q v := SymplecticTransfer.residueCard_pos₃ v
  have Y0 : 0 < ab y := finiteIdeleNorm_pos₂ y
  have sq0 : 0 < √(q v) := Real.sqrt_pos.2 q0
  have Yr0 : 0 < √(ab y) := Real.sqrt_pos.2 Y0
  have hab1 : √(ab (y * at1 v ϖ)) = √(ab y) / √(q v) := by
    rw [ab_eq, finiteIdelicNorm_mul, ← ab_eq, ← ab_eq, ideleAbs_localIdele, nrm_unif hϖ, Real.sqrt_mul Y0.le, Real.sqrt_inv]
    rfl
  have hab2 : √(ab (y * (at1 v ϖ)⁻¹)) = √(ab y) * √(q v) := by
    rw [ab_eq, finiteIdelicNorm_mul, ← ab_eq, ← ab_eq, ab_inv, ideleAbs_localIdele, nrm_unif hϖ, inv_inv, Real.sqrt_mul Y0.le]
    rfl
  have hQ : (q v : ℂ) = ((√(q v) : ℝ) : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt q0.le]
  have hT : NormalisedHeckeOperator₃ k v ϖ a (dd y 1) 1 = cc k v * (∑ b : 𝓞 F ⧸ v.asIdeal, a (GG y v ϖ b.out) 1 + (ω (at1 v ϖ) : ℂ) * a (dd (y * (at1 v ϖ)⁻¹) 1) 1) := by
    rw [Tk_eq_cc_mul_sum, Fintype.sum_option, add_comm]
    congr 2
    · exact Finset.sum_congr rfl fun b _ => by
        show a (dd y 1 * localToFiniteAdelicGL2₂ v (nn (algebraMap (𝓞 F) (Fv F v) b.out) * dd ϖ 1)) 1 = _
        rw [diagonal_mul_heckeCoset_eq]
    · show a (dd y 1 * localToFiniteAdelicGL2₂ v (dd 1 ϖ)) 1 = _
      rw [T2 hC]; rfl
  have hsum : ∑ b : 𝓞 F ⧸ v.asIdeal, a (GG y v ϖ b.out) 1 = if ‖ev v y.val‖ ≤ 1 then (q v : ℂ) * a (dd (y * at1 v ϖ) 1) 1 else 0 := by
    split_ifs with hy
    · rw [Finset.sum_congr rfl fun b _ => sum_int hS hL hC y hy ϖ b.out, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, q_card]
    · exact sum_big hS hL hC y hv hϖ hd (not_le.1 hy)
  unfold AA
  rw [hT, hsum, hab1, hab2]
  set A1 := a (dd (y * at1 v ϖ) 1) 1
  set A2 := a (dd (y * (at1 v ϖ)⁻¹) 1) 1
  set w : ℂ := ((ω (at1 v ϖ) : ℂˣ) : ℂ)
  have hs : ((√(q v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sq0.ne'
  have hY : ((√(ab y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Yr0.ne'
  have hcast1 : ((√(ab y) / √(q v) : ℝ) : ℂ) = ((√(ab y) : ℝ) : ℂ) / ((√(q v) : ℝ) : ℂ) := by push_cast; rfl
  have hcast2 : ((√(ab y) * √(q v) : ℝ) : ℂ) = ((√(ab y) : ℝ) : ℂ) * ((√(q v) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast1, hcast2]
  unfold cc
  rw [hQ, div_pow, mul_pow, ← pow_mul, mul_comm 2 k, pow_mul]
  set P := ((√(q v) : ℝ) : ℂ) ^ k with hP
  set U := ((√(ab y) : ℝ) : ℂ) ^ k with hU
  have hP0 : P ≠ 0 := pow_ne_zero _ hs
  have hU0 : U ≠ 0 := pow_ne_zero _ hY
  split_ifs with hy
  · field_simp
  · field_simp
    ring
end
end SolubleTowers.HilbertFourierSeries
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.HilbertFourierSeries
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv toV)
open SolubleTowers.H
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {k : ℕ} {S : Finset (RamanujanSelberg.Pl F)} {K : Subgroup (FiniteAdelicGL2₂ F)} {ω : (FiniteAdeles₄ F)ˣ →* ℂˣ} {a : FourierCoefficientFamily F}
theorem complexPlaces_isEmpty₂ : IsEmpty (CP F) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal w.1)⟩
theorem ab_rat {ξ : Fˣ} (h : Pos (ξ : F)) : ab (FiniteAdeleRing.unitEmbedding (𝓞 F) F ξ) = (∏ w, reE w (ξ : F))⁻¹ := by
  have := ideleNorm_principal_eq_one ξ
  have _ := complexPlaces_isEmpty₂ (F := F)
  rw [ideleNorm_eq_prod] at this
  have e1 : ∀ w, |(((principalIdele₂ F ξ).1.1 w : ℝˣ) : ℝ)| = reE w (ξ : F) := fun w => abs_of_pos (h w)
  simp only [e1, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
  exact eq_inv_of_mul_eq_one_right this
theorem rn_pos {ξ : F} (h : Pos ξ) : 0 < rn ξ :=
  Finset.prod_pos fun w _ => inv_pos.2 (Real.sqrt_pos.2 (h w))
theorem rn_sq {ξ : F} (h : Pos ξ) : rn ξ ^ 2 = (∏ w, reE w ξ)⁻¹ := by
  unfold rn
  rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun w _ => by rw [inv_pow, Real.sq_sqrt (h w).le]
theorem adelicEmbedding_diagonal_mul_diagonal (ξ : Fˣ) (y : (FiniteAdeles₄ F)ˣ) : ι (dd ξ 1) * dd y 1 = dd (FiniteAdeleRing.unitEmbedding (𝓞 F) F ξ * y) 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [ι, dd, FiniteAdeleRing.unitEmbedding, Matrix.mul_apply, Fin.sum_univ_two]
theorem coef1 (hS : FourierSeriesBasicProperties) (hC : IsHilbertCuspForm k K ω a) (y : (FiniteAdeles₄ F)ˣ) (ξ : Fˣ) (h : Pos (ξ : F)) :
    a (dd y 1) ξ = ((√(ab y) : ℝ) : ℂ) ^ k * AA k a (FiniteAdeleRing.unitEmbedding (𝓞 F) F ξ * y) := by
  have Y0 : 0 < ab y := finiteIdeleNorm_pos₂ y
  have hr := rn_pos h
  have e := coefficient_diagonal_mul hS hC.1 h (dd y 1) 1
  rw [adelicEmbedding_diagonal_mul_diagonal, one_mul] at e
  have hab : √(ab (FiniteAdeleRing.unitEmbedding (𝓞 F) F ξ * y)) = √(ab y) * rn (ξ : F) := by
    rw [ab_eq, finiteIdelicNorm_mul, ← ab_eq, ← ab_eq, ab_rat h, mul_comm, Real.sqrt_mul Y0.le, ← rn_sq h, Real.sqrt_sq hr.le]
  unfold AA
  rw [e, hab]
  have hs : ((√(ab y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Y0).ne'
  have hr' : ((rn (ξ : F) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  push_cast
  rw [mul_pow]
  field_simp
theorem coef2 (hS : FourierSeriesBasicProperties) (hA : StrongApproximationReduction) (hL : Lev S K) (hC : IsHilbertCuspForm k K ω a) (h : ∀ y, AA k a y = 0) : a = 0 := by
  have h1 : ∀ y : (FiniteAdeles₄ F)ˣ, a (dd y 1) 1 = 0 := fun y => by
    have hs : ((√(ab y) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (finiteIdeleNorm_pos₂ y)).ne'
    exact (div_eq_zero_iff.1 (h y)).resolve_right (pow_ne_zero _ hs)
  have h2 : ∀ y : (FiniteAdeles₄ F)ˣ, a (dd y 1) = 0 := fun y => by
    funext ξ
    by_contra hne
    obtain ⟨N, A, C, hN, hc⟩ := hC.1.1 (dd y 1)
    rcases ((hc ξ).1 hne).1 with h0 | hp
    · exact hne (h0 ▸ hC.2.1 _)
    · refine hne ?_
      have := coef1 hS hC y (Units.mk0 ξ (pos_ne hp)) hp
      rw [h, mul_zero] at this
      exact this
  funext g
  obtain ⟨γ, y, hγ, hu⟩ := (hA F K hL.1).2 g
  have e : g = ι γ * dd y 1 * ((ι γ * dd y 1)⁻¹ * g) := by group
  rw [e, hC.2.2.1 _ hu, coefficient_eq_zero_of_det_one hS hC.1 hγ (h2 y)]
  rfl
theorem gr_zero : HasPolynomialGrowthCoeffs (0 : F → ℂ) := ⟨1, 0, 0, one_pos, fun ξ => ⟨fun h => absurd rfl h, by simp⟩⟩
theorem gr_sum (hS : FourierSeriesBasicProperties) {I : Type} (s : Finset I) {f : I → F → ℂ} (h : ∀ i, HasPolynomialGrowthCoeffs (f i)) : HasPolynomialGrowthCoeffs fun ξ => ∑ i ∈ s, f i ξ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact gr_zero
  | insert i s hi ih =>
    have := (hS F).2.2.2.2.1 (f i) _ 1 (h i) ih
    simp only [one_smul] at this
    convert this using 1
    funext ξ
    simp [Finset.sum_insert hi]
theorem ser_sum (hS : FourierSeriesBasicProperties) {I : Type} (s : Finset I) {f : I → F → ℂ} (h : ∀ i, HasPolynomialGrowthCoeffs (f i)) {z : Pt F} (hz : Up z) :
    ser (fun ξ => ∑ i ∈ s, f i ξ) z = ∑ i ∈ s, ser (f i) z := by
  unfold ser
  simp only [Finset.sum_mul]
  exact Summable.tsum_finsetSum fun i _ => summable_fourier_series hS (h i) hz
theorem ser_smul (t : ℂ) (c : F → ℂ) (z : Pt F) : ser (fun ξ => t * c ξ) z = t * ser c z := by
  unfold ser
  rw [← tsum_mul_left]
  exact tsum_congr fun ξ => by ring
theorem MF_const_mul_sum_right_translate (hS : FourierSeriesBasicProperties) (ha : IsParallelWeightModularForm k a) {I : Type} [Fintype I] (J : I → FiniteAdelicGL2₂ F) (t : ℂ) :
    IsParallelWeightModularForm k fun g ξ => t * ∑ i, a (g * J i) ξ := by
  refine ⟨fun g => gr_smul t (gr_sum hS _ fun i => ha.1 _), fun γ hγ g z hz => ?_⟩
  have up := up_act hγ hz
  rw [ser_smul, ser_smul, ser_sum hS _ (fun i => ha.1 _) up, ser_sum hS _ (fun i => ha.1 _) hz]
  have e : ∑ i, ser (a (ι γ * g * J i)) (act (re2 γ) z) = jk k (re2 γ) z * ∑ i, ser (a (g * J i)) z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ha.2 γ hγ _ z hz]
  rw [e]; ring
theorem Tk_mul_right_of_mem (hE : HkE) (hL : Lev S K) (hC : IsHilbertCuspForm k K ω a) {v : RamanujanSelberg.Pl F} (hv : v ∉ S) {ϖ : (Fv F v)ˣ} (hϖ : Unif v ϖ) {u : FiniteAdelicGL2₂ F} (hu : u ∈ K) (g : FiniteAdelicGL2₂ F) :
    NormalisedHeckeOperator₃ k v ϖ a (g * u) = NormalisedHeckeOperator₃ k v ϖ a g := by
  funext ξ
  rw [Tk_eq_cc_mul_sum, Tk_eq_cc_mul_sum]
  congr 1
  have hu₀ := (hL.2 v hv).2 u hu
  set u₀ := GeneralLinearGroup.map (ev v) u with hu₀d
  have hk : ∀ x ∈ RamanujanSelberg.KO v 2, localToFiniteAdelicGL2₂ v x ∈ K := (hL.2 v hv).1
  let u' : FiniteAdelicGL2₂ F := (localToFiniteAdelicGL2₂ v u₀)⁻¹ * u
  have hu'K : u' ∈ K := K.mul_mem (K.inv_mem (hk _ hu₀)) hu
  have hu'v : GeneralLinearGroup.map (ev v) u' = 1 := by
    simp only [u', map_mul, map_inv, map_component_localEmbedding, ← hu₀d, inv_mul_cancel]
  have e : ∀ i, g * u * localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i) = g * localToFiniteAdelicGL2₂ v (u₀ * HeckeCosetRepresentatives₄ v ϖ i) * u' := fun i => by
    have h1 : u = localToFiniteAdelicGL2₂ v u₀ * u' := by simp [u']
    have h2 : localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i) * u' = u' * localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i) := localEmbedding_comm_of_component_one v _ hu'v
    calc g * u * localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i) = g * (localToFiniteAdelicGL2₂ v u₀ * u') * localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i) := by rw [← h1]
      _ = g * localToFiniteAdelicGL2₂ v u₀ * (u' * localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i)) := by simp only [mul_assoc]
      _ = g * localToFiniteAdelicGL2₂ v u₀ * (localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i) * u') := by rw [h2]
      _ = _ := by rw [map_mul]; simp only [mul_assoc]
  let ψ : GLv (Fin 2) v → ℂ := fun h => a (g * localToFiniteAdelicGL2₂ v h) ξ
  have hψ : ∀ x ∈ RamanujanSelberg.KO v 2, ∀ h, ψ (h * x) = ψ h := fun x hx h => by
    simp only [ψ, map_mul, ← mul_assoc]
    rw [hC.2.2.1 _ (hk x hx)]
  have key := (hE F v ϖ ψ hϖ hψ).2.2.2 u₀ hu₀
  rw [TT_eq, TT_eq] at key
  simp only [e, hC.2.2.1 _ hu'K]
  simpa [ψ] using key
theorem Cu_Tk_of_notMem (hS : FourierSeriesBasicProperties) (hE : HkE) (hL : Lev S K) (hC : IsHilbertCuspForm k K ω a) {v : RamanujanSelberg.Pl F} (hv : v ∉ S) {ϖ : (Fv F v)ˣ} (hϖ : Unif v ϖ) :
    IsHilbertCuspForm k K ω (NormalisedHeckeOperator₃ k v ϖ a) := by
  refine ⟨?_, fun g => ?_, fun u hu g => Tk_mul_right_of_mem hE hL hC hv hϖ hu g, fun z g => ?_⟩
  · have e : NormalisedHeckeOperator₃ k v ϖ a = fun g ξ => cc k v * ∑ i, a (g * localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i)) ξ := funext₂ (Tk_eq_cc_mul_sum k v ϖ a)
    rw [e]
    exact MF_const_mul_sum_right_translate hS hC.1 _ _
  · rw [Tk_eq_cc_mul_sum]
    simp [hC.2.1]
  · funext ξ
    rw [Tk_eq_cc_mul_sum, Pi.smul_apply, Tk_eq_cc_mul_sum, smul_eq_mul]
    have e : ∑ i, a (dd z z * g * localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i)) ξ = (ω z : ℂ) * ∑ i, a (g * localToFiniteAdelicGL2₂ v (HeckeCosetRepresentatives₄ v ϖ i)) ξ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hC.2.2.2, Pi.smul_apply, smul_eq_mul]
    rw [e]; ring
theorem Tk_eq_of_uniformizers (hL : Lev S K) (hC : IsHilbertCuspForm k K ω a) {v : RamanujanSelberg.Pl F} (hv : v ∉ S) {ϖ ϖ' : (Fv F v)ˣ} (hϖ : Unif v ϖ) (hϖ' : Unif v ϖ') :
    NormalisedHeckeOperator₃ k v ϖ' a = NormalisedHeckeOperator₃ k v ϖ a := by
  funext g ξ
  rw [Tk_eq_cc_mul_sum, Tk_eq_cc_mul_sum]
  congr 1
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  let e : (Fv F v)ˣ := ϖ⁻¹ * ϖ'
  have hn : ‖e.val‖ = 1 := by
    have h0 : ‖ϖ'.val‖ = ‖ϖ.val‖ := by rw [nrm_unif hϖ, nrm_unif hϖ']
    simp only [e, Units.val_mul, norm_mul, h0]
    rw [← norm_mul, Units.inv_mul, norm_one]
  have hk : ∀ x ∈ RamanujanSelberg.KO v 2, localToFiniteAdelicGL2₂ v x ∈ K := (hL.2 v hv).1
  have hϖe : ϖ' = ϖ * e := by simp [e]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i with
  | none =>
    have : HeckeCosetRepresentatives₄ v ϖ' none = HeckeCosetRepresentatives₄ v ϖ none * dd 1 e := by
      show dd 1 ϖ' = dd 1 ϖ * dd 1 e
      rw [diagonal_mul_diagonal_eq, one_mul, ← hϖe]
    rw [this, map_mul, ← mul_assoc, hC.2.2.1 _ (hk _ (diagonal_mem_maximalCompact_of_norm_one (by simp) hn))]
  | some b =>
    have : HeckeCosetRepresentatives₄ v ϖ' (some b) = HeckeCosetRepresentatives₄ v ϖ (some b) * dd e 1 := by
      show nn _ * dd ϖ' 1 = nn _ * dd ϖ 1 * dd e 1
      rw [mul_assoc, diagonal_mul_diagonal_eq, one_mul, ← hϖe]
    rw [this, map_mul, ← mul_assoc, hC.2.2.1 _ (hk _ (diagonal_mem_maximalCompact_of_norm_one hn (by simp)))]
theorem Tk_Tk_comm_of_ne {v v' : RamanujanSelberg.Pl F} (h : v ≠ v') (ϖ : (Fv F v)ˣ) (ϖ' : (Fv F v')ˣ) : NormalisedHeckeOperator₃ k v ϖ (NormalisedHeckeOperator₃ k v' ϖ' a) = NormalisedHeckeOperator₃ k v' ϖ' (NormalisedHeckeOperator₃ k v ϖ a) := by
  funext g ξ
  simp only [Tk_eq_cc_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm, mul_assoc g, mul_assoc g, jf_mul_jf_comm_of_ne h]
end SolubleTowers.HilbertFourierSeries
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv toV)
open SolubleTowers.HilbertFourierSeries
theorem hkC (hS : FourierSeriesBasicProperties) (hA : StrongApproximationReduction) (hE : HkE) : HkC := fun F _ _ _ => by
  have hD : differentIdeal ℤ (𝓞 F) ≠ 0 := differentIdeal_ne_bot
  refine ⟨(Ideal.finite_factors hD).toFinset, fun k S K ω a hL hC => ⟨fun y ξ h => coef1 hS hC y ξ h, coef2 hS hA hL hC, fun v hv ϖ hϖ => ?_⟩⟩
  have hvS : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
  have hd : ¬ differentIdeal ℤ (𝓞 F) ≤ v.asIdeal := fun h => hv (Finset.mem_union_right _ (by
    rw [Set.Finite.mem_toFinset]
    exact Ideal.dvd_iff_le.2 h))
  refine ⟨Cu_Tk_of_notMem hS hE hL hC hvS hϖ, fun y hy => ?_, fun y => AA_Tk_eq_ite_add hS hL hC y hvS hϖ hd, fun v' hv' ϖ' hϖ' => ?_⟩
  · unfold AA
    rw [a_zero hS hL hC y hvS hd hy, zero_div]
  · by_cases e : v = v'
    · subst e
      rw [Tk_eq_of_uniformizers hL hC hvS hϖ hϖ', Tk_eq_of_uniformizers hL (Cu_Tk_of_notMem hS hE hL hC hvS hϖ) hvS hϖ hϖ']
    · exact Tk_Tk_comm_of_ne e ϖ ϖ'
theorem mulC_thm (hS : FourierSeriesBasicProperties) : CuspFormMulModularForm := fun F _ _ _ k w K ω a b ha hb hK hz => by
  have P := fun g => (hS F).2.2.2.1 (a g) (b g) (ha.1.1 g) (hb.1 g)
  refine ⟨⟨fun g => (P g).1, fun γ hγ g z hz' => ?_⟩, fun g => ?_, fun u hu g => ?_, fun z g => ?_⟩
  · have e1 := (P (ι γ * g)).2.2 _ (up_act hγ hz')
    have e2 := (P g).2.2 z hz'
    have e3 : jk (k + w) (re2 γ) z = jk k (re2 γ) z * jk w (re2 γ) z := pow_add ..
    show ser (fun ξ => ∑ᶠ η, a (ι γ * g) η * b (ι γ * g) (ξ - η)) _ = _ * ser (fun ξ => ∑ᶠ η, a g η * b g (ξ - η)) z
    rw [e1, e2, e3, ha.1.2 γ hγ g z hz', hb.2 γ hγ g z hz']
    ring
  · refine finsum_eq_zero_of_forall_eq_zero fun η => ?_
    by_contra hne
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    obtain ⟨N, A, C, hN, hc⟩ := ha.1.1 g
    obtain ⟨N', A', C', hN', hc'⟩ := hb.1 g
    obtain ⟨w'⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have w0 : (⟨w', IsTotallyReal.isReal w'⟩ : RP F) = ⟨w', IsTotallyReal.isReal w'⟩ := rfl
    rcases ((hc η).1 h1).1 with h0 | hp
    · exact h1 (h0 ▸ ha.2.1 g)
    · rcases ((hc' _).1 h2).1 with h0 | hq
      · have : η = 0 := by simpa using h0
        exact pos_ne hp this
      · have a1 := hp ⟨w', IsTotallyReal.isReal w'⟩
        have a2 := hq ⟨w', IsTotallyReal.isReal w'⟩
        rw [zero_sub, map_neg] at a2
        linarith
  · funext ξ
    show (∑ᶠ η, a (g * u) η * b (g * u) (ξ - η)) = ∑ᶠ η, a g η * b g (ξ - η)
    rw [ha.2.2.1 u hu, hK u hu]
  · funext ξ
    show (∑ᶠ η, a (dd z z * g) η * b (dd z z * g) (ξ - η)) = (ω z : ℂ) * ∑ᶠ η, a g η * b g (ξ - η)
    rw [ha.2.2.2, hz, mul_finsum]
    exact finsum_congr fun η => by simp [mul_assoc]
end SolubleTowers.H
end
end
