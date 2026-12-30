import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.TorusScaling
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.BlockStatement
section
open MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.AJacB

def ExpTaylorRemainder (k : ℕ) (t : ℝ) : ℂ := Complex.exp (t * Complex.I) - ∑ j ∈ Finset.range k, (t * Complex.I) ^ j / (j.factorial : ℂ)

theorem hasDerivAt_Ek_succ (k : ℕ) (t : ℝ) : HasDerivAt (ExpTaylorRemainder (k + 1)) (Complex.I * ExpTaylorRemainder k t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I)) (Complex.exp (t * Complex.I) * Complex.I) t := h1.cexp
  have h3 : ∀ j : ℕ, HasDerivAt (fun s : ℝ => ((s : ℂ) * Complex.I) ^ (j + 1) / ((j + 1).factorial : ℂ))
      (Complex.I * (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))) t := fun j => by
    refine ((h1.pow (j + 1)).div_const (((j + 1).factorial : ℂ))).congr_deriv ?_
    have f0 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have f1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (j + 1 : ℕ).succ_ne_zero
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast at f1 ⊢
    field_simp
  have h4 : HasDerivAt (fun s : ℝ => ∑ j ∈ Finset.range (k + 1), ((s : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
      (∑ j ∈ Finset.range k, Complex.I * (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))) t := by
    have e : (fun s : ℝ => ∑ j ∈ Finset.range (k + 1), ((s : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) =
        fun s : ℝ => (∑ j ∈ Finset.range k, ((s : ℂ) * Complex.I) ^ (j + 1) / ((j + 1).factorial : ℂ)) + 1 := by
      funext s
      rw [Finset.sum_range_succ']
      simp
    rw [e]
    exact (HasDerivAt.fun_sum fun j _ => h3 j).add_const _
  have h5 : HasDerivAt (ExpTaylorRemainder (k + 1)) _ t := h2.sub h4
  refine h5.congr_deriv ?_
  rw [ExpTaylorRemainder, mul_sub, Finset.mul_sum]
  ring

theorem Ek_succ_zero (k : ℕ) : ExpTaylorRemainder (k + 1) 0 = 0 := by
  simp only [ExpTaylorRemainder, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [Finset.sum_range_succ']
  simp [zero_pow]

theorem norm_Ek_le_two_mul_pow (k : ℕ) (t : ℝ) : ‖ExpTaylorRemainder k t‖ ≤ 2 * |t| ^ k := by
  induction k generalizing t with
  | zero =>
    simp only [ExpTaylorRemainder, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one]
    rw [Complex.norm_exp_ofReal_mul_I]; norm_num
  | succ k ih =>
    have b : ∀ s ∈ segment ℝ (0 : ℝ) t, ‖Complex.I * ExpTaylorRemainder k s‖ ≤ 2 * |t| ^ k := fun s hs => by
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (ih s).trans ?_
      have : |s| ≤ |t| := by
        rw [segment_eq_uIcc] at hs
        rcases le_total 0 t with h | h
        · rw [uIcc_of_le h] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
        · rw [uIcc_of_ge h] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
      gcongr
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ExpTaylorRemainder (k + 1)) (f' := fun s => Complex.I * ExpTaylorRemainder k s)
      (s := segment ℝ (0 : ℝ) t) (fun s _ => (hasDerivAt_Ek_succ k s).hasDerivWithinAt) b (convex_segment _ _)
      (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    rw [Ek_succ_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
    rw [pow_succ, ← mul_assoc]
    exact this

theorem Ek_succ_eq_sub (k : ℕ) (t : ℝ) : ExpTaylorRemainder (k + 1) t = ExpTaylorRemainder k t - (t * Complex.I) ^ k / (k.factorial : ℂ) := by
  rw [ExpTaylorRemainder, ExpTaylorRemainder, Finset.sum_range_succ]; ring

theorem norm_Ek_le_rpow_sub_half {k : ℕ} (hk : 0 < k) (t : ℝ) : ‖ExpTaylorRemainder k t‖ ≤ 4 * |t| ^ ((k : ℝ) - 1 / 2) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rcases eq_or_ne t 0 with rfl | t0
  · rw [Ek_succ_zero]; simp; positivity
  have tp : 0 < |t| := abs_pos.2 t0
  have e1 : ((k + 1 : ℕ) : ℝ) - 1 / 2 = k + 1 / 2 := by push_cast; ring
  rw [e1, Real.rpow_add tp, Real.rpow_natCast]
  rcases le_total |t| 1 with h | h
  · have a : |t| ≤ |t| ^ ((1 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge tp h (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    calc ‖ExpTaylorRemainder (k + 1) t‖ ≤ 2 * |t| ^ (k + 1) := norm_Ek_le_two_mul_pow _ _
      _ = 2 * (|t| ^ k * |t|) := by rw [pow_succ]
      _ ≤ 2 * (|t| ^ k * |t| ^ ((1 : ℝ) / 2)) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg tp.le k) (Real.rpow_nonneg tp.le ((1 : ℝ) / 2))]
  · have a : 1 ≤ |t| ^ ((1 : ℝ) / 2) := Real.one_le_rpow h (by norm_num)
    have b : ‖(t * Complex.I : ℂ) ^ k / (k.factorial : ℂ)‖ ≤ |t| ^ k := by
      rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, Complex.norm_natCast]
      exact div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero)
    calc ‖ExpTaylorRemainder (k + 1) t‖ ≤ ‖ExpTaylorRemainder k t‖ + ‖(t * Complex.I : ℂ) ^ k / (k.factorial : ℂ)‖ := by rw [Ek_succ_eq_sub]; exact norm_sub_le _ _
      _ ≤ 2 * |t| ^ k + |t| ^ k := add_le_add (norm_Ek_le_two_mul_pow _ _) b
      _ = 3 * |t| ^ k * 1 := by ring
      _ ≤ 4 * |t| ^ k * |t| ^ ((1 : ℝ) / 2) := by
        have := pow_nonneg tp.le k
        nlinarith
      _ = _ := by ring

def wt (k : ℕ) (x : ℝ) : ℝ := ((1 + |x|) ^ (k + 1))⁻¹
def DecayWeightThreeHalves (x : ℝ) : ℝ := (1 + ‖x‖) ^ (-(3 / 2 : ℝ))
theorem wt_pos (k : ℕ) (x : ℝ) : 0 < wt k x := by have := abs_nonneg x; unfold wt; positivity
theorem wt_le_one (k : ℕ) (x : ℝ) : wt k x ≤ 1 := by
  have := abs_nonneg x
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
theorem integrable_Vw : Integrable DecayWeightThreeHalves := integrable_one_add_norm (by simp; norm_num)
theorem zero_lt_Vw (x : ℝ) : 0 < DecayWeightThreeHalves x := by have := norm_nonneg x; unfold DecayWeightThreeHalves; positivity
theorem wt_mul_abs_pow_le_decayWeightThreeHalves {k : ℕ} (hk : 0 < k) {j : ℕ} (hj : j < k) (x : ℝ) : wt k x * |x| ^ j ≤ DecayWeightThreeHalves x := by
  have a := abs_nonneg x
  have b : (1 : ℝ) ≤ 1 + |x| := by linarith
  have p : (0 : ℝ) < 1 + |x| := by linarith
  have c : |x| ^ j ≤ (1 + |x|) ^ j := by gcongr; linarith
  have d : wt k x * |x| ^ j ≤ ((1 + |x|) ^ 2)⁻¹ := by
    calc wt k x * |x| ^ j ≤ ((1 + |x|) ^ (k + 1))⁻¹ * (1 + |x|) ^ (k - 1) := by
          unfold wt; gcongr
          · exact c.trans (pow_le_pow_right₀ b (by omega))
      _ = ((1 + |x|) ^ 2)⁻¹ := by
          have : k + 1 = (k - 1) + 2 := by omega
          rw [this, pow_add, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine d.trans ?_
  rw [DecayWeightThreeHalves, Real.norm_eq_abs, Real.rpow_neg p.le, ← Real.rpow_natCast]
  exact inv_anti₀ (by positivity) (Real.rpow_le_rpow_of_exponent_le b (by norm_num))
theorem wt_le_decayWeightThreeHalves {k : ℕ} (hk : 0 < k) (x : ℝ) : wt k x ≤ DecayWeightThreeHalves x := by
  simpa using wt_mul_abs_pow_le_decayWeightThreeHalves hk hk x
theorem wt_half {k : ℕ} (hk : 0 < k) (x : ℝ) : wt k x * |x| ^ ((k : ℝ) - 1 / 2) ≤ DecayWeightThreeHalves x := by
  have a := abs_nonneg x
  have p : (0 : ℝ) < 1 + |x| := by linarith
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  calc wt k x * |x| ^ ((k : ℝ) - 1 / 2) ≤ ((1 + |x|) ^ (k + 1))⁻¹ * (1 + |x|) ^ ((k : ℝ) - 1 / 2) := by
        unfold wt; gcongr
        · linarith
        · linarith
    _ = DecayWeightThreeHalves x := by
        rw [DecayWeightThreeHalves, Real.norm_eq_abs, ← Real.rpow_natCast, ← Real.rpow_neg p.le, ← Real.rpow_add p]
        congr 1; push_cast; ring

variable {S : Type} [Fintype S] [DecidableEq S]

theorem measurePreserving_funUnique_real {ι : Type} [i : Fintype ι] [Unique ι] : MeasurePreserving (MeasurableEquiv.funUnique ι ℝ) volume volume := by
  obtain rfl : i = Unique.fintype := Subsingleton.elim _ _
  exact volume_preserving_funUnique _ _

theorem int_zero {G : (S → ℝ) → ℂ} (hG : Integrable G) (q : S) (h : ∀ y, ∫ x, G (Function.update y q x) = 0) :
    ∫ y, G y = 0 := by
  letI : Fintype {p : S // p = q} := Subtype.fintype _
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : S => ℝ) (· = q)
  have mp : MeasurePreserving e volume volume := volume_preserving_piEquivPiSubtypeProd (fun _ : S => ℝ) (· = q)
  have : Unique {p : S // p = q} := Unique.subtypeEq q
  let u := MeasurableEquiv.funUnique {p : S // p = q} ℝ
  have mu : MeasurePreserving u volume volume := measurePreserving_funUnique_real
  have i1 : Integrable (G ∘ e.symm) ((volume : Measure ({p : S // p = q} → ℝ)).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp.symm e).integrable_comp_of_integrable hG
  have e1 : ∫ y, G y = ∫ z, G (e.symm z) := ((mp.symm e).integral_comp' (g := G)).symm
  rw [e1, Measure.volume_eq_prod]
  show ∫ z, (G ∘ e.symm) z ∂_ = 0
  rw [integral_prod_symm _ i1]
  refine integral_eq_zero_of_ae (.of_forall fun b => ?_)
  show ∫ a, G (e.symm (a, b)) = 0
  have e2 : ∫ a, G (e.symm (a, b)) = ∫ x : ℝ, G (e.symm (u.symm x, b)) :=
    ((mu.symm u).integral_comp' (g := fun a => G (e.symm (a, b)))).symm
  rw [e2, ← h (e.symm (fun _ => 0, b))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show G _ = G _
  congr 1
  funext p
  by_cases hp : p = q
  · subst hp
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, u]
  · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hp, Function.update]

def Tay (k : ℕ) (s x : ℝ) : ℂ := ∑ j ∈ Finset.range k, ((s * x : ℝ) * Complex.I) ^ j / (j.factorial : ℂ)
theorem exp_eq_Ek_add_taylor (k : ℕ) (s x : ℝ) : Complex.exp ((s * x : ℝ) * Complex.I) = ExpTaylorRemainder k (s * x) + Tay k s x := by
  rw [ExpTaylorRemainder, Tay]; ring
theorem continuous_Ek (k : ℕ) : Continuous (ExpTaylorRemainder k) := by unfold ExpTaylorRemainder; fun_prop
theorem Tay_cont (k : ℕ) (s : ℝ) : Continuous (Tay k s) := by unfold Tay; fun_prop

def fac (κ : S → ℕ) (s : S → ℝ) (T : Finset S) (p : S) (x : ℝ) : ℂ :=
  if p ∈ T then ExpTaylorRemainder (κ p) (s p * x) else Complex.exp ((s p * x : ℝ) * Complex.I)
theorem fac_cont (κ : S → ℕ) (s : S → ℝ) (T : Finset S) (p : S) : Continuous (fac κ s T p) := by
  unfold fac
  split_ifs
  · exact (continuous_Ek _).comp (by fun_prop)
  · fun_prop
theorem fac_le {κ : S → ℕ} (hκ : ∀ p, 0 < κ p) (s : S → ℝ) (T : Finset S) (p : S) (x : ℝ) :
    wt (κ p) x * ‖fac κ s T p x‖ ≤ (if p ∈ T then 4 * |s p| ^ ((κ p : ℝ) - 1 / 2) else 1) * DecayWeightThreeHalves x := by
  have v := zero_lt_Vw x
  have w := wt_pos (κ p) x
  unfold fac
  split_ifs
  · have a := norm_Ek_le_rpow_sub_half (hκ p) (s p * x)
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] at a
    have b := wt_half (hκ p) x
    calc wt (κ p) x * ‖ExpTaylorRemainder (κ p) (s p * x)‖ ≤ wt (κ p) x * (4 * (|s p| ^ ((κ p : ℝ) - 1 / 2) * |x| ^ ((κ p : ℝ) - 1 / 2))) := by gcongr
      _ = 4 * |s p| ^ ((κ p : ℝ) - 1 / 2) * (wt (κ p) x * |x| ^ ((κ p : ℝ) - 1 / 2)) := by ring
      _ ≤ _ := by gcongr
  · rw [Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
    exact wt_le_decayWeightThreeHalves (hκ p) x

theorem slice_bd {φ : (S → ℝ) → ℂ} {A : ℝ} {κ : S → ℕ} (hb : ∀ y, ‖φ y‖ ≤ A * ∏ p, wt (κ p) (y p)) (y q x) :
    ‖φ (Function.update y q x)‖ ≤ A * wt (κ q) x := by
  have A0 : 0 ≤ A := by
    have := (norm_nonneg _).trans (hb y)
    exact nonneg_of_mul_nonneg_left this (Finset.prod_pos fun p _ => wt_pos _ _)
  refine (hb _).trans (mul_le_mul_of_nonneg_left ?_ A0)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), Function.update_self]
  refine mul_le_of_le_one_right (wt_pos _ _).le (Finset.prod_le_one₀ (fun p _ => (wt_pos _ _).le) fun p _ => wt_le_one _ _)

theorem slice_int {φ : (S → ℝ) → ℂ} {A : ℝ} {κ : S → ℕ} (hκ : ∀ p, 0 < κ p) (hc : Continuous φ)
    (hb : ∀ y, ‖φ y‖ ≤ A * ∏ p, wt (κ p) (y p)) (y q) {j : ℕ} (hj : j < κ q) :
    Integrable fun x : ℝ => φ (Function.update y q x) * (x : ℂ) ^ j := by
  have A0 : 0 ≤ A := by
    have := (norm_nonneg _).trans (hb y)
    exact nonneg_of_mul_nonneg_left this (Finset.prod_pos fun p _ => wt_pos _ _)
  refine (integrable_Vw.const_mul A).mono' ?_ (.of_forall fun x => ?_)
  · exact (Continuous.aestronglyMeasurable ((hc.comp (by fun_prop)).mul (by fun_prop)))
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ A * wt (κ q) x * |x| ^ j := by gcongr; exact slice_bd hb y q x
      _ = A * (wt (κ q) x * |x| ^ j) := by ring
      _ ≤ _ := by gcongr; exact wt_mul_abs_pow_le_decayWeightThreeHalves (hκ q) hj x

end UnitaryWhittaker.AJacB
end
end
section
open MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryWhittaker.AJacB
variable {S : Type} [Fintype S] [DecidableEq S]

def TaylorRemainderIntegrand (φ : (S → ℝ) → ℂ) (κ : S → ℕ) (s : S → ℝ) (T : Finset S) (y : S → ℝ) : ℂ := φ y * ∏ p, fac κ s T p (y p)

theorem Ps_cont {φ : (S → ℝ) → ℂ} (hc : Continuous φ) (κ s T) : Continuous (TaylorRemainderIntegrand φ κ s T) := by
  unfold TaylorRemainderIntegrand
  exact hc.mul (continuous_finsetProd _ fun p _ => (fac_cont κ s T p).comp (continuous_apply p))

theorem Ps_le {φ : (S → ℝ) → ℂ} {A : ℝ} {κ : S → ℕ} (hκ : ∀ p, 0 < κ p) (hb : ∀ y, ‖φ y‖ ≤ A * ∏ p, wt (κ p) (y p)) (s T y) :
    ‖TaylorRemainderIntegrand φ κ s T y‖ ≤ A * ∏ p, (if p ∈ T then 4 * |s p| ^ ((κ p : ℝ) - 1 / 2) else 1) * DecayWeightThreeHalves (y p) := by
  have A0 : 0 ≤ A := by
    have := (norm_nonneg _).trans (hb y)
    exact nonneg_of_mul_nonneg_left this (Finset.prod_pos fun p _ => wt_pos _ _)
  rw [TaylorRemainderIntegrand, norm_mul, norm_prod]
  calc _ ≤ (A * ∏ p, wt (κ p) (y p)) * ∏ p, ‖fac κ s T p (y p)‖ := by gcongr; exact hb y
    _ = A * ∏ p, (wt (κ p) (y p) * ‖fac κ s T p (y p)‖) := by rw [Finset.prod_mul_distrib]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p _ => mul_nonneg (wt_pos _ _).le (norm_nonneg _))
        fun p _ => fac_le hκ s T p (y p)) A0

theorem prod_int (c : S → ℝ) : Integrable fun y : S → ℝ => ∏ p, c p * DecayWeightThreeHalves (y p) :=
  Integrable.fintype_prod fun p => integrable_Vw.const_mul (c p)

theorem Ps_int {φ : (S → ℝ) → ℂ} {A : ℝ} {κ : S → ℕ} (hκ : ∀ p, 0 < κ p) (hc : Continuous φ)
    (hb : ∀ y, ‖φ y‖ ≤ A * ∏ p, wt (κ p) (y p)) (s T) : Integrable (TaylorRemainderIntegrand φ κ s T) :=
  ((prod_int _).const_mul A).mono' (Ps_cont hc κ s T).aestronglyMeasurable (.of_forall (Ps_le hκ hb s T))

theorem Ps_step {φ : (S → ℝ) → ℂ} {A : ℝ} {κ : S → ℕ} (hκ : ∀ p, 0 < κ p) (hc : Continuous φ)
    (hb : ∀ y, ‖φ y‖ ≤ A * ∏ p, wt (κ p) (y p))
    (hm : ∀ p y j, j < κ p → ∫ x : ℝ, φ (Function.update y p x) * (x : ℂ) ^ j = 0) (s) {T : Finset S} {q : S} (hq : q ∉ T) :
    ∫ y, TaylorRemainderIntegrand φ κ s T y = ∫ y, TaylorRemainderIntegrand φ κ s (insert q T) y := by
  rw [← sub_eq_zero, ← integral_sub (Ps_int hκ hc hb s _) (Ps_int hκ hc hb s _)]
  refine int_zero ((Ps_int hκ hc hb s _).sub (Ps_int hκ hc hb s _)) q fun y => ?_
  have ne : ∀ p ∈ Finset.univ.erase q, ∀ x, fac κ s (insert q T) p x = fac κ s T p x := fun p hp x => by
    have : p ≠ q := Finset.ne_of_mem_erase hp
    simp [fac, this]
  have key : ∀ x : ℝ, TaylorRemainderIntegrand φ κ s T (Function.update y q x) - TaylorRemainderIntegrand φ κ s (insert q T) (Function.update y q x) =
      (∏ p ∈ Finset.univ.erase q, fac κ s T p (y p)) *
        ∑ j ∈ Finset.range (κ q), ((s q * Complex.I) ^ j / (j.factorial : ℂ)) * (φ (Function.update y q x) * (x : ℂ) ^ j) := fun x => by
    simp only [TaylorRemainderIntegrand]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q), ← Finset.mul_prod_erase (a := q) _ (fun p => fac κ s (insert q T) p _) (Finset.mem_univ q)]
    have e1 : ∀ (T' : Finset S), ∏ p ∈ Finset.univ.erase q, fac κ s T' p (Function.update y q x p) =
        ∏ p ∈ Finset.univ.erase q, fac κ s T' p (y p) := fun T' =>
      Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
    rw [e1, e1, Finset.prod_congr rfl fun p hp => ne p hp (y p), Function.update_self]
    have f1 : fac κ s T q x = ExpTaylorRemainder (κ q) (s q * x) + Tay (κ q) (s q) x := by
      rw [fac, if_neg hq, exp_eq_Ek_add_taylor]
    have f2 : fac κ s (insert q T) q x = ExpTaylorRemainder (κ q) (s q * x) := by simp [fac]
    rw [f1, f2, Tay]
    have : ∀ j, (((s q * x : ℝ) : ℂ) * Complex.I) ^ j / (j.factorial : ℂ) = ((s q * Complex.I) ^ j / (j.factorial : ℂ)) * (x : ℂ) ^ j := fun j => by
      push_cast; rw [show (s q : ℂ) * x * Complex.I = (s q * Complex.I) * x by ring, mul_pow]; ring
    simp only [this]
    have : φ (Function.update y q x) * ((ExpTaylorRemainder (κ q) (s q * x) + ∑ j ∈ Finset.range (κ q), ((s q * Complex.I) ^ j / (j.factorial : ℂ)) * (x : ℂ) ^ j) * ∏ p ∈ Finset.univ.erase q, fac κ s T p (y p)) -
      φ (Function.update y q x) * (ExpTaylorRemainder (κ q) (s q * x) * ∏ p ∈ Finset.univ.erase q, fac κ s T p (y p)) =
      (∏ p ∈ Finset.univ.erase q, fac κ s T p (y p)) * (φ (Function.update y q x) * ∑ j ∈ Finset.range (κ q), ((s q * Complex.I) ^ j / (j.factorial : ℂ)) * (x : ℂ) ^ j) := by ring
    rw [this, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  show ∫ x : ℝ, (TaylorRemainderIntegrand φ κ s T - TaylorRemainderIntegrand φ κ s (insert q T)) (Function.update y q x) = 0
  simp only [Pi.sub_apply, key]
  rw [integral_const_mul, integral_finsetSum _ fun j hj =>
    (slice_int hκ hc hb y q (Finset.mem_range.1 hj)).const_mul _]
  simp only [integral_const_mul]
  rw [Finset.sum_eq_zero fun j hj => by rw [hm q y j (Finset.mem_range.1 hj), mul_zero], mul_zero]

theorem Ps_all {φ : (S → ℝ) → ℂ} {A : ℝ} {κ : S → ℕ} (hκ : ∀ p, 0 < κ p) (hc : Continuous φ)
    (hb : ∀ y, ‖φ y‖ ≤ A * ∏ p, wt (κ p) (y p))
    (hm : ∀ p y j, j < κ p → ∫ x : ℝ, φ (Function.update y p x) * (x : ℂ) ^ j = 0) (s) (T : Finset S) :
    ∫ y, TaylorRemainderIntegrand φ κ s ∅ y = ∫ y, TaylorRemainderIntegrand φ κ s T y := by
  induction T using Finset.induction_on with
  | empty => rfl
  | insert q T hq ih => rw [ih, Ps_step hκ hc hb hm s hq]

theorem c_le {k : ℕ} (hk : 0 < k) (t : ℝ) {I : ℝ} (I0 : 0 ≤ I) :
    (if |t| ≤ 1 then 4 * |2 * Real.pi * t| ^ ((k : ℝ) - 1 / 2) else 1) * I ≤
      (4 * (2 * Real.pi) ^ ((k : ℝ) - 1 / 2) + 1) * I * min 1 (|t| ^ ((k : ℝ) - 1 / 2)) := by
  have k1 : (0 : ℝ) ≤ (k : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have tw : 0 ≤ (2 * Real.pi) ^ ((k : ℝ) - 1 / 2) := by positivity
  split_ifs with h1
  · have h2 : |t| ^ ((k : ℝ) - 1 / 2) ≤ 1 := Real.rpow_le_one (abs_nonneg _) h1 k1
    rw [min_eq_right h2]
    have e : |2 * Real.pi * t| ^ ((k : ℝ) - 1 / 2) = (2 * Real.pi) ^ ((k : ℝ) - 1 / 2) * |t| ^ ((k : ℝ) - 1 / 2) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Real.mul_rpow (by positivity) (abs_nonneg _)]
    rw [e]
    have := Real.rpow_nonneg (abs_nonneg t) ((k : ℝ) - 1 / 2)
    nlinarith [mul_nonneg (mul_nonneg tw this) I0, mul_nonneg this I0]
  · have h2 : 1 ≤ |t| ^ ((k : ℝ) - 1 / 2) := Real.one_le_rpow (not_le.1 h1).le k1
    rw [min_eq_left h2]
    nlinarith [mul_nonneg tw I0]

theorem norm_fourier_le_of_vanishing_moments (κ : S → ℕ) (hκ : ∀ p, 0 < κ p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : (S → ℝ) → ℂ) (A : ℝ), Continuous φ →
    (∀ y, ‖φ y‖ ≤ A * ∏ p, wt (κ p) (y p)) →
    (∀ p y j, j < κ p → ∫ x : ℝ, φ (Function.update y p x) * (x : ℂ) ^ j = 0) → ∀ t : S → ℝ,
      ‖∫ y : S → ℝ, φ y * Complex.exp ((2 * Real.pi * ∑ p, t p * y p : ℝ) * Complex.I)‖ ≤
        C * A * ∏ p, min 1 (|t p| ^ ((κ p : ℝ) - 1 / 2)) := by
  have I0 : 0 ≤ ∫ x, DecayWeightThreeHalves x := integral_nonneg fun x => (zero_lt_Vw x).le
  refine ⟨∏ p, (4 * (2 * Real.pi) ^ ((κ p : ℝ) - 1 / 2) + 1) * ∫ x, DecayWeightThreeHalves x, Finset.prod_nonneg fun p _ => by positivity, fun φ A hc hb hm t => ?_⟩
  have A0 : 0 ≤ A := by
    have := (norm_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left this (Finset.prod_pos fun p _ => wt_pos _ _)
  let s : S → ℝ := fun p => 2 * Real.pi * t p
  let T : Finset S := Finset.univ.filter fun p => |t p| ≤ 1
  have e0 : ∀ y : S → ℝ, φ y * Complex.exp ((2 * Real.pi * ∑ p, t p * y p : ℝ) * Complex.I) = TaylorRemainderIntegrand φ κ s ∅ y := fun y => by
    rw [TaylorRemainderIntegrand]
    congr 1
    simp only [fac, Finset.notMem_empty, if_false]
    rw [← Complex.exp_sum, ← Finset.sum_mul]
    congr 2
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by simp only [s]; push_cast; ring
  simp only [e0]
  rw [Ps_all hκ hc hb hm s T]
  let c : S → ℝ := fun p => if p ∈ T then 4 * |s p| ^ ((κ p : ℝ) - 1 / 2) else 1
  have c0 : ∀ p, 0 ≤ c p := fun p => by simp only [c]; split_ifs <;> positivity
  have s1 : ‖∫ y, TaylorRemainderIntegrand φ κ s T y‖ ≤ ∫ y : S → ℝ, A * ∏ p, c p * DecayWeightThreeHalves (y p) :=
    norm_integral_le_of_norm_le ((prod_int c).const_mul A) (.of_forall (Ps_le hκ hb s T))
  have s2 : ∫ y : S → ℝ, A * ∏ p, c p * DecayWeightThreeHalves (y p) = A * ∏ p, (c p * ∫ x, DecayWeightThreeHalves x) := by
    rw [integral_const_mul, integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (fun p x => c p * DecayWeightThreeHalves x)]
    simp only [integral_const_mul]
  have s3 : ∀ p, c p * ∫ x, DecayWeightThreeHalves x ≤ ((4 * (2 * Real.pi) ^ ((κ p : ℝ) - 1 / 2) + 1) * ∫ x, DecayWeightThreeHalves x) * min 1 (|t p| ^ ((κ p : ℝ) - 1 / 2)) := fun p => by
    have := c_le (hκ p) (t p) I0
    have e : c p = if |t p| ≤ 1 then 4 * |2 * Real.pi * t p| ^ ((κ p : ℝ) - 1 / 2) else 1 := by simp [c, T, s]
    rw [e]; exact this
  refine s1.trans ?_
  rw [s2]
  calc A * ∏ p, (c p * ∫ x, DecayWeightThreeHalves x) ≤ A * ∏ p, (((4 * (2 * Real.pi) ^ ((κ p : ℝ) - 1 / 2) + 1) * ∫ x, DecayWeightThreeHalves x) * min 1 (|t p| ^ ((κ p : ℝ) - 1 / 2))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun p _ => mul_nonneg (c0 p) I0) fun p _ => s3 p) A0
    _ = _ := by rw [Finset.prod_mul_distrib]; ring
end UnitaryWhittaker.AJacB
end
end
section
open Matrix MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.AJacB
variable {n : ℕ}
def nx (i : Fin n) : Fin n := if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i
def HasDisjointPairBlocks (k : Fin n → ℕ) : Prop := ∀ i, 0 < k i → ∃ j : Fin n, j.val = i.val + 1 ∧ k j = 0
def bot (k : Fin n → ℕ) (a : Fin n) : Prop := ∃ j : Fin n, j.val + 1 = a.val ∧ 0 < k j
open Classical in
def pe (k : Fin n → ℕ) (a : Fin n) : Fin n := if 0 < k a then nx a else ArchimedeanWhittakerTheory.R.st k a
variable {k : Fin n → ℕ}
theorem nx_val_eq_succ (h : HasDisjointPairBlocks k) {i : Fin n} (hi : 0 < k i) : (nx i).val = i.val + 1 := by
  obtain ⟨j, e, -⟩ := h i hi
  have : i.val + 1 < n := e ▸ j.2
  simp [nx, this]
theorem apply_nx_eq_zero (h : HasDisjointPairBlocks k) {i : Fin n} (hi : 0 < k i) : k (nx i) = 0 := by
  obtain ⟨j, e, z⟩ := h i hi
  have : nx i = j := Fin.ext ((nx_val_eq_succ h hi).trans e.symm)
  rw [this, z]
theorem bot_nx_of_pos (h : HasDisjointPairBlocks k) {i : Fin n} (hi : 0 < k i) : bot k (nx i) := ⟨i, (nx_val_eq_succ h hi).symm, hi⟩
theorem blockStart_nextIndex₂ (h : HasDisjointPairBlocks k) {i : Fin n} (hi : 0 < k i) : ArchimedeanWhittakerTheory.R.st k (nx i) = i := by
  have P : ∃ j : Fin n, j.val + 1 = (nx i).val ∧ 0 < k j := bot_nx_of_pos h hi
  unfold ArchimedeanWhittakerTheory.R.st
  rw [dif_pos P]
  have := P.choose_spec.1
  have e := nx_val_eq_succ h hi
  exact Fin.ext (by omega)
theorem st_not {a : Fin n} (ha : ¬ bot k a) : ArchimedeanWhittakerTheory.R.st k a = a := by
  have P : ¬ ∃ j : Fin n, j.val + 1 = a.val ∧ 0 < k j := ha
  unfold ArchimedeanWhittakerTheory.R.st; rw [dif_neg P]
theorem bot_eq {a : Fin n} (h : HasDisjointPairBlocks k) (ha : bot k a) : 0 < k (ArchimedeanWhittakerTheory.R.st k a) ∧ nx (ArchimedeanWhittakerTheory.R.st k a) = a := by
  obtain ⟨j, e, z⟩ := ha
  have : a = nx j := Fin.ext (by rw [nx_val_eq_succ h z]; omega)
  rw [this, blockStart_nextIndex₂ h z]
  exact ⟨z, rfl⟩
theorem top_not_bot (h : HasDisjointPairBlocks k) {a : Fin n} (ha : 0 < k a) : ¬ bot k a := fun b => by
  have := bot_eq h b
  rw [← this.2, apply_nx_eq_zero h this.1] at ha
  exact absurd ha (lt_irrefl _)
theorem pe_eq_nx_of_pos {a : Fin n} (ha : 0 < k a) : pe k a = nx a := by simp [pe, ha]
theorem pe_nx_eq_self_of_pos (h : HasDisjointPairBlocks k) {a : Fin n} (ha : 0 < k a) : pe k (nx a) = a := by
  have : ¬ 0 < k (nx a) := by rw [apply_nx_eq_zero h ha]; exact lt_irrefl _
  simp only [pe, this, if_false]
  exact blockStart_nextIndex₂ h ha
theorem pe_eq_self_of_not_pos_of_not_bot {a : Fin n} (h1 : ¬ 0 < k a) (h2 : ¬ bot k a) : pe k a = a := by
  simp only [pe, h1, if_false]; exact st_not h2
theorem pe_involutive (h : HasDisjointPairBlocks k) : Function.Involutive (pe k) := fun a => by
  by_cases h1 : 0 < k a
  · rw [pe_eq_nx_of_pos h1, pe_nx_eq_self_of_pos h h1]
  · by_cases h2 : bot k a
    · obtain ⟨p, q⟩ := bot_eq h h2
      rw [← q, pe_nx_eq_self_of_pos h p, pe_eq_nx_of_pos p]
    · rw [pe_eq_self_of_not_pos_of_not_bot h1 h2, pe_eq_self_of_not_pos_of_not_bot h1 h2]
def pP (h : HasDisjointPairBlocks k) : Equiv.Perm (Fin n) := (pe_involutive h).toPerm
theorem pP_apply_eq_pe (h : HasDisjointPairBlocks k) (a : Fin n) : pP h a = pe k a := rfl

open Classical in
theorem sum_E (h : HasDisjointPairBlocks k) (E L : Fin n → ℝ) (hE : ∀ i, 0 < k i → E (nx i) = -E i) (h0 : ∀ a, ¬ 0 < k a → ¬ bot k a → E a = 0) :
    ∑ a, E a * L a = ∑ a, if 0 < k a then E a * (L a - L (nx a)) else 0 := by
  have b : ∑ a, (if 0 < k a then E (nx a) * L (nx a) else 0) = ∑ a, if bot k a then E a * L a else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_nbij' nx (ArchimedeanWhittakerTheory.R.st k) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact bot_nx_of_pos h ha
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact (bot_eq h ha).1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact blockStart_nextIndex₂ h ha
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact (bot_eq h ha).2
  have c : ∑ a, (if 0 < k a then E a * (L a - L (nx a)) else 0) =
      (∑ a, if 0 < k a then E a * L a else 0) + ∑ a, if 0 < k a then E (nx a) * L (nx a) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with q
    · rw [hE a q]; ring
    · simp
  rw [c, b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases q : 0 < k a
  · simp [q, top_not_bot h q]
  · by_cases r : bot k a
    · simp [q, r]
    · simp [q, r, h0 a q r]

theorem re_rhoB_nx (h : HasDisjointPairBlocks k) {i : Fin n} (hi : 0 < k i) : (AutomorphicRepresentationsGL.rhoB n (nx i)).re = (AutomorphicRepresentationsGL.rhoB n i).re - 1 := by
  rw [LocalHarmonicAnalysis.Lr.L.rho_re, LocalHarmonicAnalysis.Lr.L.rho_re, nx_val_eq_succ h hi]; push_cast; ring

theorem exp_le (h : HasDisjointPairBlocks k) (x : Fin n → ℝ) (hx : ∀ a, 0 < x a) (σ μ : Fin n → ℝ)
    (h1 : ∀ i, 0 < k i → μ i = σ i + k i / 2 ∧ μ (nx i) = σ i - k i / 2 ∧ σ (nx i) = σ i)
    (h2 : ∀ a, ¬ 0 < k a → ¬ bot k a → μ a = σ a) :
    (∏ a, x (pe k a) ^ (μ a + (AutomorphicRepresentationsGL.rhoB n a).re)) *
      (∏ a, if 0 < k a then (x a / x (nx a)) * min 1 ((x a / x (nx a)) ^ ((k a : ℝ) - 1 / 2)) else 1) ≤
    ∏ a, x a ^ (σ a + (AutomorphicRepresentationsGL.rhoB n a).re) := by
  classical
  have e1 : ∏ a, x (pe k a) ^ (μ a + (AutomorphicRepresentationsGL.rhoB n a).re) = ∏ a, x a ^ (μ (pe k a) + (AutomorphicRepresentationsGL.rhoB n (pe k a)).re) := by
    rw [← Equiv.prod_comp (pP h) (fun a => x a ^ (μ (pe k a) + (AutomorphicRepresentationsGL.rhoB n (pe k a)).re))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [pP_apply_eq_pe, pe_involutive h a]
  let E : Fin n → ℝ := fun a => μ (pe k a) + (AutomorphicRepresentationsGL.rhoB n (pe k a)).re - σ a - (AutomorphicRepresentationsGL.rhoB n a).re
  have eT : ∀ i, 0 < k i → E i = -(k i / 2 + 1) := fun i hi => by
    simp only [E]; rw [pe_eq_nx_of_pos hi, (h1 i hi).2.1, re_rhoB_nx h hi]; ring
  have eB : ∀ i, 0 < k i → E (nx i) = k i / 2 + 1 := fun i hi => by
    simp only [E]; rw [pe_nx_eq_self_of_pos h hi, (h1 i hi).1, (h1 i hi).2.2, re_rhoB_nx h hi]; ring
  have e0 : ∀ a, ¬ 0 < k a → ¬ bot k a → E a = 0 := fun a p q => by
    simp only [E]; rw [pe_eq_self_of_not_pos_of_not_bot p q, h2 a p q]; ring
  have s := sum_E h E (fun a => Real.log (x a)) (fun i hi => by rw [eT i hi, eB i hi]; ring) e0
  have e2 : ∏ a, x a ^ (μ (pe k a) + (AutomorphicRepresentationsGL.rhoB n (pe k a)).re) = (∏ a, x a ^ (σ a + (AutomorphicRepresentationsGL.rhoB n a).re)) *
      ∏ a, if 0 < k a then (x a / x (nx a)) ^ (-((k a : ℝ) / 2 + 1)) else 1 := by
    have q : ∀ a, x a ^ (μ (pe k a) + (AutomorphicRepresentationsGL.rhoB n (pe k a)).re) = x a ^ (σ a + (AutomorphicRepresentationsGL.rhoB n a).re) * Real.exp (E a * Real.log (x a)) := fun a => by
      rw [mul_comm (E a), Real.exp_mul, Real.exp_log (hx a), ← Real.rpow_add (hx a)]
      congr 1; simp only [E]; ring
    simp only [q, Finset.prod_mul_distrib]
    congr 1
    rw [← Real.exp_sum, s, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    split_ifs with r
    · rw [eT a r, Real.rpow_def_of_pos (div_pos (hx _) (hx _)), Real.log_div (hx _).ne' (hx _).ne', mul_comm]
    · simp
  rw [e1, e2, mul_assoc]
  have P : 0 ≤ ∏ a, x a ^ (σ a + (AutomorphicRepresentationsGL.rhoB n a).re) := Finset.prod_nonneg fun a _ => (Real.rpow_pos_of_pos (hx a) _).le
  refine mul_le_of_le_one_right P ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_one₀ (fun a _ => ?_) fun a _ => ?_
  · split_ifs with r
    · have t := div_pos (hx a) (hx (nx a))
      have : 0 ≤ min 1 ((x a / x (nx a)) ^ ((k a : ℝ) - 1 / 2)) := le_min zero_le_one (Real.rpow_pos_of_pos t _).le
      have := Real.rpow_pos_of_pos t (-((k a : ℝ) / 2 + 1))
      positivity
    · simp
  · split_ifs with r
    · set t := x a / x (nx a) with ht
      have t0 : 0 < t := div_pos (hx a) (hx (nx a))
      have k1 : (1 : ℝ) ≤ k a := by exact_mod_cast r
      have a1 : t ^ (-((k a : ℝ) / 2 + 1)) * t = t ^ (-((k a : ℝ) / 2)) := by
        nth_rw 2 [← Real.rpow_one t]
        rw [← Real.rpow_add t0]; congr 1; ring
      rw [← mul_assoc, a1]
      rcases le_total 1 t with q | q
      · refine (mul_le_of_le_one_right (Real.rpow_pos_of_pos t0 _).le (min_le_left _ _)).trans ?_
        exact Real.rpow_le_one_of_one_le_of_nonpos q (by linarith)
      · calc _ ≤ t ^ (-((k a : ℝ) / 2)) * t ^ ((k a : ℝ) - 1 / 2) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_pos_of_pos t0 _).le
          _ = t ^ (((k a : ℝ) - 1) / 2) := by rw [← Real.rpow_add t0]; congr 1; ring
          _ ≤ 1 := Real.rpow_le_one t0.le q (by linarith)
    · simp

theorem exp_eq (h : HasDisjointPairBlocks k) (x : Fin n → ℝ) (hx : ∀ a, 0 < x a) (σ : Fin n → ℝ) (hσ : ∀ i, 0 < k i → σ (nx i) = σ i) :
    (∏ a, x (pe k a).rev ^ (σ a + (AutomorphicRepresentationsGL.rhoB n a).re)) *
      (∏ a, if 0 < k a then (x (nx a).rev)⁻¹ * x a.rev else 1) = ∏ a, x a.rev ^ (σ a + (AutomorphicRepresentationsGL.rhoB n a).re) := by
  classical
  have e1 : ∏ a, x (pe k a).rev ^ (σ a + (AutomorphicRepresentationsGL.rhoB n a).re) = ∏ a, x a.rev ^ (σ (pe k a) + (AutomorphicRepresentationsGL.rhoB n (pe k a)).re) := by
    rw [← Equiv.prod_comp (pP h) (fun a => x a.rev ^ (σ (pe k a) + (AutomorphicRepresentationsGL.rhoB n (pe k a)).re))]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [pP_apply_eq_pe, pe_involutive h a]
  let E : Fin n → ℝ := fun a => σ (pe k a) + (AutomorphicRepresentationsGL.rhoB n (pe k a)).re - σ a - (AutomorphicRepresentationsGL.rhoB n a).re
  have eT : ∀ i, 0 < k i → E i = -1 := fun i hi => by
    simp only [E]; rw [pe_eq_nx_of_pos hi, hσ i hi, re_rhoB_nx h hi]; ring
  have eB : ∀ i, 0 < k i → E (nx i) = 1 := fun i hi => by
    simp only [E]; rw [pe_nx_eq_self_of_pos h hi, hσ i hi, re_rhoB_nx h hi]; ring
  have e0 : ∀ a, ¬ 0 < k a → ¬ bot k a → E a = 0 := fun a p q => by
    simp only [E]; rw [pe_eq_self_of_not_pos_of_not_bot p q]; ring
  have s := sum_E h E (fun a => Real.log (x a.rev)) (fun i hi => by rw [eT i hi, eB i hi]; ring) e0
  have q : ∀ a, x a.rev ^ (σ (pe k a) + (AutomorphicRepresentationsGL.rhoB n (pe k a)).re) = x a.rev ^ (σ a + (AutomorphicRepresentationsGL.rhoB n a).re) * Real.exp (E a * Real.log (x a.rev)) := fun a => by
    rw [mul_comm (E a), Real.exp_mul, Real.exp_log (hx _), ← Real.rpow_add (hx _)]
    congr 1; simp only [E]; ring
  rw [e1]
  simp only [q, Finset.prod_mul_distrib]
  rw [← Real.exp_sum, s, Real.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
  refine mul_eq_left₀ (Finset.prod_pos fun a _ => Real.rpow_pos_of_pos (hx _) _).ne' |>.2 ?_
  refine Finset.prod_eq_one fun a _ => ?_
  split_ifs with r
  · rw [eT a r, ← Real.exp_log (mul_pos (inv_pos.2 (hx (nx a).rev)) (hx a.rev)), ← Real.exp_add, Real.log_mul (inv_pos.2 (hx _)).ne' (hx _).ne', Real.log_inv]
    simp
  · simp
end UnitaryWhittaker.AJacB
end
end
section
open Matrix MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.AJacB
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L ArchimedeanWhittakerTheory.Jac UnitaryWhittaker.AJac0
variable {n : ℕ} {k : Fin n → ℕ}
def Sup (k : Fin n → ℕ) (v : Fin n → ℝ) : Prop := ∀ a, ¬ 0 < k a → v a = 0
theorem lt_nx_of_pos (h : HasDisjointPairBlocks k) {i : Fin n} (hi : 0 < k i) : i < nx i := Fin.lt_def.2 (by rw [nx_val_eq_succ h hi]; omega)
theorem sup_top {v : Fin n → ℝ} (hv : Sup k v) {a : Fin n} (ha : v a ≠ 0) : 0 < k a := by
  by_contra q; exact ha (hv a q)
def BlockRootCoordinates (v : Fin n → ℝ) (p : AboveDiagonalIndex₃ n) : ℝ := if p.1.1 = (nx p.1.2.rev).rev then v p.1.2.rev else 0
def nS (v : Fin n → ℝ) : G ℝ n := uG (BlockRootCoordinates v)
theorem sU_Yv_apply_eq_ite (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) (r c : Fin n) :
    sU (BlockRootCoordinates v) r c = if r = (nx c.rev).rev then v c.rev else 0 := by
  by_cases q : r < c
  · simp [sU, BlockRootCoordinates, q]
  · rw [sU, dif_neg q]
    split_ifs with e
    · by_contra z
      have t := sup_top hv (Ne.symm z)
      refine q (Fin.lt_def.2 ?_)
      have e1 := nx_val_eq_succ h t
      have e2 : ((nx c.rev).rev).val = n - ((nx c.rev).val + 1) := Fin.val_rev _
      have e3 : c.rev.val = n - (c.val + 1) := Fin.val_rev _
      have a1 := (nx c.rev).2
      have a2 := c.2
      rw [e]
      omega
    · rfl
theorem Yv_map_add (v v' : Fin n → ℝ) : BlockRootCoordinates (v + v') = BlockRootCoordinates v + BlockRootCoordinates v' := funext fun p => by
  simp only [BlockRootCoordinates, Pi.add_apply]; split_ifs <;> simp
theorem sU_map_add (y y' : AboveDiagonalIndex₃ n → ℝ) : sU (y + y') = sU y + sU y' := by
  ext a b; simp only [sU, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
theorem sq_zero (h : HasDisjointPairBlocks k) {v v' : Fin n → ℝ} (hv : Sup k v) (hv' : Sup k v') : sU (BlockRootCoordinates v) * sU (BlockRootCoordinates v') = 0 := by
  ext r c
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [sU_Yv_apply_eq_ite h hv, sU_Yv_apply_eq_ite h hv']
  split_ifs with e1 e2
  · by_cases z : v' c.rev = 0
    · simp [z]
    · have t := sup_top hv' z
      have : d.rev = nx c.rev := by rw [e2]; simp
      rw [this, hv _ (by rw [apply_nx_eq_zero h t]; exact lt_irrefl _)]
      simp
  · simp
  · simp
  · simp
theorem blockUnipotent_add₅ (h : HasDisjointPairBlocks k) {v v' : Fin n → ℝ} (hv : Sup k v) (hv' : Sup k v') : nS (v + v') = nS v * nS v' := Units.ext (by
  rw [Units.val_mul, nS, nS, nS, unitriangularOf_val, unitriangularOf_val, unitriangularOf_val, Yv_map_add, sU_map_add, mul_add, add_mul, add_mul, sq_zero h hv hv']
  simp only [one_mul, mul_one, add_zero]
  abel)
theorem Yv_map_zero : BlockRootCoordinates (0 : Fin n → ℝ) = 0 := funext fun p => by simp [BlockRootCoordinates]
theorem blockUnipotent_zero₈ : nS (0 : Fin n → ℝ) = 1 := Units.ext (by
  rw [nS, unitriangularOf_val, Yv_map_zero]; ext a b; simp [sU])
theorem Sup.add {v v' : Fin n → ℝ} (hv : Sup k v) (hv' : Sup k v') : Sup k (v + v') := fun a ha => by
  simp [hv a ha, hv' a ha]
theorem Sup.neg {v : Fin n → ℝ} (hv : Sup k v) : Sup k (-v) := fun a ha => by simp [hv a ha]
theorem Sup.zero : Sup k (0 : Fin n → ℝ) := fun a _ => rfl
theorem nS_inv (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) : (nS v)⁻¹ = nS (-v) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← blockUnipotent_add₅ h hv hv.neg, add_neg_cancel, blockUnipotent_zero₈]
def Lw (v : Fin n → ℝ) : G ℝ n := Jn n ℝ * nS v * Jn n ℝ
theorem Lw_val_apply_eq_one_add_ite (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) (a b : Fin n) :
    (Lw v).val a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b + if a = nx b then v b else 0 := by
  rw [Lw, Units.val_mul, mul_J, Units.val_mul, J_mul, nS, unitriangularOf_val, Matrix.add_apply, sU_Yv_apply_eq_ite h hv]
  simp only [Fin.rev_rev, Fin.rev_inj, Matrix.one_apply]
theorem Lw_add_eq_mul (h : HasDisjointPairBlocks k) {v v' : Fin n → ℝ} (hv : Sup k v) (hv' : Sup k v') : Lw (v + v') = Lw v * Lw v' := by
  have j : Jn n ℝ * Jn n ℝ = 1 := SymplecticTransfer.Jn_mul_self_eq_one
  rw [Lw, Lw, Lw, blockUnipotent_add₅ h hv hv']
  calc _ = Jn n ℝ * nS v * 1 * nS v' * Jn n ℝ := by group
    _ = _ := by rw [← j]; group
def BlockPermutationMatrix₂ (k : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℝ := fun a c => if pe k a = c then 1 else 0
theorem blockPermutationMatrix_mul_apply (M : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) : (BlockPermutationMatrix₂ k * M) a c = M (pe k a) c := by
  rw [Matrix.mul_apply]; simp [BlockPermutationMatrix₂]
theorem blockPermutationMatrix_mul_self (h : HasDisjointPairBlocks k) : BlockPermutationMatrix₂ k * BlockPermutationMatrix₂ k = 1 := by
  ext a c
  rw [blockPermutationMatrix_mul_apply, BlockPermutationMatrix₂, pe_involutive h a, Matrix.one_apply]
def sM (h : HasDisjointPairBlocks k) : G ℝ n := ⟨BlockPermutationMatrix₂ k, BlockPermutationMatrix₂ k, blockPermutationMatrix_mul_self h, blockPermutationMatrix_mul_self h⟩
theorem sM_val_apply_eq_ite (h : HasDisjointPairBlocks k) (a c : Fin n) : (sM h).val a c = if pe k a = c then 1 else 0 := rfl
theorem sM_mul_apply_eq_permute_rows (h : HasDisjointPairBlocks k) (M : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) : ((sM h).val * M) a c = M (pe k a) c := blockPermutationMatrix_mul_apply M a c
theorem mul_sM_apply (h : HasDisjointPairBlocks k) (M : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) : (M * (sM h).val) a c = M a (pe k c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (pe k c)]
  · rw [sM_val_apply_eq_ite, if_pos (pe_involutive h c), mul_one]
  · intro d _ q
    rw [sM_val_apply_eq_ite, if_neg (fun e => q (by rw [← e, pe_involutive h d])), mul_zero]
  · simp
theorem sM_mul_self (h : HasDisjointPairBlocks k) : sM h * sM h = 1 := Units.ext (by
  ext a c
  rw [Units.val_mul, sM_mul_apply_eq_permute_rows, sM_val_apply_eq_ite, pe_involutive h a]; rfl)
theorem sM_mem_maximalCompact (h : HasDisjointPairBlocks k) : sM h ∈ MaximalCompactGL ℝ n := mem_unitaryMaximalCompact.2 (by
  have : (sM h).valᴴ = (sM h).val := by
    ext a c
    simp only [conjTranspose_apply, sM_val_apply_eq_ite, star_trivial]
    have : pe k c = a ↔ pe k a = c := ⟨fun e => by rw [← e, pe_involutive h], fun e => by rw [← e, pe_involutive h]⟩
    simp only [this]
  rw [this, ← Units.val_mul, sM_mul_self]; rfl)
def nU (h : HasDisjointPairBlocks k) (v : Fin n → ℝ) : G ℝ n := sM h * Lw v * sM h
theorem nU_val_apply (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) (a c : Fin n) :
    (nU h v).val a c = (1 : Matrix (Fin n) (Fin n) ℝ) a c + if c = nx a then v a else 0 := by
  rw [nU, Units.val_mul, mul_sM_apply, Units.val_mul, sM_mul_apply_eq_permute_rows, Lw_val_apply_eq_one_add_ite h hv]
  have i1 : (1 : Matrix (Fin n) (Fin n) ℝ) (pe k a) (pe k c) = (1 : Matrix (Fin n) (Fin n) ℝ) a c := by
    simp only [Matrix.one_apply, (pe_involutive h).injective.eq_iff]
  rw [i1]
  congr 1
  by_cases t : 0 < k (pe k c)
  · have ec : c = nx (pe k c) := by rw [← pe_eq_nx_of_pos t, pe_involutive h]
    by_cases e : a = pe k c
    · rw [if_pos (by rw [e, pe_involutive h]; exact ec), if_pos (by rw [e]; exact ec), ← e]
    · rw [if_neg (fun q => e ((pe_involutive h).injective (by rw [q, pe_involutive h]; exact ec.symm)))]
      split_ifs with q
      · by_contra y
        have ta := sup_top hv (Ne.symm y)
        exact e (by rw [q, ← pe_eq_nx_of_pos ta, pe_involutive h])
      · rfl
  · rw [hv _ t, ite_self]
    split_ifs with q
    · by_contra y
      have ta := sup_top hv (Ne.symm y)
      exact t (by rw [q, ← pe_eq_nx_of_pos ta, pe_involutive h]; exact ta)
    · rfl
theorem uniT_nU (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) : UniT (nU h v) := fun a c q => by
  rw [nU_val_apply h hv]
  split_ifs with e
  · by_cases z : v a = 0
    · simp [z]
    · have := lt_nx_of_pos h (sup_top hv z)
      exact absurd q (not_le.2 (e ▸ this))
  · simp
theorem nU_add (h : HasDisjointPairBlocks k) {v v' : Fin n → ℝ} (hv : Sup k v) (hv' : Sup k v') : nU h (v + v') = nU h v * nU h v' := by
  have j := sM_mul_self h
  rw [nU, nU, nU, Lw_add_eq_mul h hv hv']
  calc _ = sM h * Lw v * 1 * Lw v' * sM h := by group
    _ = _ := by rw [← j]; group
theorem lowerBlockElement_zero : Lw (0 : Fin n → ℝ) = 1 := by
  rw [Lw, blockUnipotent_zero₈, mul_one]; exact SymplecticTransfer.Jn_mul_self_eq_one
theorem nU_zero (h : HasDisjointPairBlocks k) : nU h 0 = 1 := by
  rw [nU, lowerBlockElement_zero, mul_one, sM_mul_self]
theorem pe_succ_or_pred_or_fixed (h : HasDisjointPairBlocks k) (x : Fin n) : (0 < k x ∧ (pe k x).val = x.val + 1) ∨ (bot k x ∧ (pe k x).val + 1 = x.val ∧ 0 < k (pe k x)) ∨
    (¬ 0 < k x ∧ ¬ bot k x ∧ pe k x = x) := by
  by_cases t : 0 < k x
  · exact .inl ⟨t, by rw [pe_eq_nx_of_pos t, nx_val_eq_succ h t]⟩
  · by_cases b : bot k x
    · obtain ⟨p, q⟩ := bot_eq h b
      have e : pe k x = ArchimedeanWhittakerTheory.R.st k x := by simp [pe, t]
      refine .inr (.inl ⟨b, ?_, e ▸ p⟩)
      rw [e]; nth_rw 2 [← q]; rw [nx_val_eq_succ h p]
    · exact .inr (.inr ⟨t, b, pe_eq_self_of_not_pos_of_not_bot t b⟩)
theorem pe_lt_pe_or_swapped_of_lt (h : HasDisjointPairBlocks k) {a c : Fin n} (q : c < a) : pe k c < pe k a ∨ ∃ i, 0 < k i ∧ pe k a = i ∧ pe k c = nx i := by
  have q' := Fin.lt_def.1 q
  have ne : (pe k a).val ≠ (pe k c).val := fun e => q.ne ((pe_involutive h).injective (Fin.ext e)).symm
  by_cases z : (pe k c).val < (pe k a).val
  · exact .inl (Fin.lt_def.2 z)
  · right
    rcases pe_succ_or_pred_or_fixed h a with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases pe_succ_or_pred_or_fixed h c with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · omega
    · omega
    · rw [c3] at z ne; omega
    · have e : pe k a = c := Fin.ext (by omega)
      exact ⟨c, c1, e, pe_eq_nx_of_pos c1⟩
    · omega
    · rw [c3] at z ne; omega
    · rw [a3] at z ne; omega
    · rw [a3] at z ne; omega
    · rw [a3, c3] at z; omega
def wy (k : Fin n → ℕ) (b : G ℝ n) (v : Fin n → ℝ) (a : Fin n) : ℝ :=
  if 0 < k a then (b.val a (nx a) + v a * b.val (nx a) (nx a)) / b.val a a else 0
theorem sup_wy (b : G ℝ n) (v : Fin n → ℝ) : Sup k (wy k b v) := fun a ha => by simp [wy, ha]
theorem Q_val (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) (b : G ℝ n) (a c : Fin n) :
    ((nU h v).val * b.val) a c = b.val a c + v a * b.val (nx a) c := by
  rw [Matrix.mul_apply]
  simp only [nU_val_apply h hv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [Matrix.one_apply]
theorem R_val (h : HasDisjointPairBlocks k) {w : Fin n → ℝ} (hw : Sup k w) (Q : Matrix (Fin n) (Fin n) ℝ) (a c : Fin n) :
    (Q * (nU h (-w)).val) a c = Q a c - @ite _ (bot k c) (Classical.dec _) (Q a (ArchimedeanWhittakerTheory.R.st k c) * w (ArchimedeanWhittakerTheory.R.st k c)) 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [nU_val_apply h hw.neg, mul_add, Finset.sum_add_distrib]
  have e1 : ∑ d, Q a d * (1 : Matrix (Fin n) (Fin n) ℝ) d c = Q a c := by simp [Matrix.one_apply]
  rw [e1, sub_eq_add_neg]
  congr 1
  split_ifs with bc
  · obtain ⟨p, q⟩ := bot_eq h bc
    rw [Finset.sum_eq_single (ArchimedeanWhittakerTheory.R.st k c)]
    · rw [if_pos q.symm]; simp
    · intro d _ e
      split_ifs with f
      · have : ¬ 0 < k d := fun t => e (by rw [f, blockStart_nextIndex₂ h t])
        simp [hw d this]
      · simp
    · simp
  · rw [neg_zero]
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with f
    · have : ¬ 0 < k d := fun t => bc (f ▸ bot_nx_of_pos h t)
      simp [hw d this]
    · simp
theorem bt0 {b : G ℝ n} (hb : b.val.BlockTriangular id) {a c : Fin n} (q : c < a) : b.val a c = 0 := hb q
theorem Q_low (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) {b : G ℝ n} (hb : b.val.BlockTriangular id) {a c : Fin n} (q : c < a) :
    ((nU h v).val * b.val) a c = 0 := by
  rw [Q_val h hv, bt0 hb q]
  by_cases z : v a = 0
  · simp [z]
  · rw [bt0 hb (q.trans (lt_nx_of_pos h (sup_top hv z))), mul_zero, add_zero]
theorem st_lt (h : HasDisjointPairBlocks k) {c : Fin n} (bc : bot k c) : ArchimedeanWhittakerTheory.R.st k c < c := by
  obtain ⟨p, q⟩ := bot_eq h bc
  nth_rw 2 [← q]
  exact lt_nx_of_pos h p
theorem loc_id (h : HasDisjointPairBlocks k) {v : Fin n → ℝ} (hv : Sup k v) {b : G ℝ n} (hb : b.val.BlockTriangular id) :
    ∃ B : G ℝ n, B.val.BlockTriangular id ∧ (∀ a, B.val a a = b.val (pe k a) (pe k a)) ∧
      Lw v * sM h * b = B * Lw (wy k b v) * sM h := by
  classical
  set w := wy k b v with hw
  have sw : Sup k w := sup_wy b v
  let Bp : G ℝ n := nU h v * b * nU h (-w)
  have Bv : ∀ a c, Bp.val a c = ((nU h v).val * b.val) a c -
      if bot k c then ((nU h v).val * b.val) a (ArchimedeanWhittakerTheory.R.st k c) * w (ArchimedeanWhittakerTheory.R.st k c) else 0 := fun a c => by
    show ((nU h v * b).val * (nU h (-w)).val) a c = _
    rw [R_val h sw, Units.val_mul]
  have T1 : ∀ a c, c < a → Bp.val a c = 0 := fun a c q => by
    rw [Bv, Q_low h hv hb q]
    split_ifs with bc
    · rw [Q_low h hv hb ((st_lt h bc).trans q)]; simp
    · simp
  have T2 : ∀ a, Bp.val a a = b.val a a := fun a => by
    rw [Bv]
    have : ((nU h v).val * b.val) a a = b.val a a := by
      rw [Q_val h hv]
      by_cases z : v a = 0
      · simp [z]
      · rw [bt0 hb (lt_nx_of_pos h (sup_top hv z)), mul_zero, add_zero]
    rw [this]
    split_ifs with bc
    · rw [Q_low h hv hb (st_lt h bc)]; simp
    · simp
  have T3 : ∀ i, 0 < k i → Bp.val i (nx i) = 0 := fun i t => by
    have b0 : b.val i i ≠ 0 := tri_ne hb i
    rw [Bv, if_pos (bot_nx_of_pos h t), blockStart_nextIndex₂ h t, Q_val h hv, Q_val h hv, bt0 hb (lt_nx_of_pos h t), mul_zero, add_zero]
    simp only [hw, wy, t, if_true]
    field_simp
    ring
  let B : G ℝ n := sM h * Bp * sM h
  have BV : ∀ a c, B.val a c = Bp.val (pe k a) (pe k c) := fun a c => by
    show ((sM h * Bp).val * (sM h).val) a c = _
    rw [mul_sM_apply, Units.val_mul, sM_mul_apply_eq_permute_rows]
  refine ⟨B, fun a c q => ?_, fun a => by rw [BV, T2], ?_⟩
  · have q' : c < a := q
    rw [BV]
    rcases pe_lt_pe_or_swapped_of_lt h q' with r | ⟨i, t, e1, e2⟩
    · exact T1 _ _ r
    · rw [e1, e2]; exact T3 i t
  · have s2 := sM_mul_self h
    have e1 : nU h (-w) * nU h w = 1 := by
      rw [← nU_add h sw.neg sw, neg_add_cancel, nU_zero]
    calc Lw v * sM h * b = sM h * (sM h * Lw v * sM h) * b := by
          rw [show sM h * (sM h * Lw v * sM h) = (sM h * sM h) * Lw v * sM h by group, s2, one_mul]
      _ = sM h * (nU h v * b * (nU h (-w) * nU h w)) := by rw [e1, mul_one, nU]; group
      _ = _ := by
          simp only [B, Bp, nU]
          group
end UnitaryWhittaker.AJacB
end
end
