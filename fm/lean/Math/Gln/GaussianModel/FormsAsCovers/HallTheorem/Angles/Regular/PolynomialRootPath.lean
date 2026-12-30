import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.HilbertPolynomialJets
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open Finset Polynomial Complex ComplexConjugate

variable {r : ℕ}

def charge (r : ℕ) (p : ℂ[X]) : CentralCharge r := ∑ k : Fin (r + 1), p.coeff k • ofRealCLM.comp (.proj k)

theorem centralCharge_apply (p) (v : Jet r) : charge r p v = ∑ k : Fin (r + 1), p.coeff k * v k := by simp [charge]

theorem step_centralCharge (γ p) : step 0 γ (charge r p) = charge r (p * (X + C γ)) := by
  ext1 v
  simp only [step_apply, quot_zero, centralCharge_apply, mul_add, coeff_add, add_mul, sum_add_distrib, coeff_mul_C, mul_sum]
  refine congrArg₂ _ ?_ (sum_congr rfl fun _ _ => by ring)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]; simp [der_apply]; rfl

variable (r) in
theorem exists_separate : ∃ c > 0, ∀ v : Jet r, ∃ k ≤ r, c * ‖v‖ ≤ ‖charge r ((X + C (-I)) ^ k) v‖ := by
  obtain ⟨c, p, h⟩ := exists_apart (isCompact_sphere (0 : Jet r) 1) (fun (k : Fin (r + 1)) v => ‖charge r ((X + C (-I)) ^ k.1) v‖) (fun _ => by fun_prop) fun v m => by
    by_contra! z
    refine ne_zero_of_mem_unit_sphere ⟨v, m⟩ (funext fun k => WellFoundedLT.induction (motive := (v · = 0)) k fun k ih => ?_)
    specialize z k
    rw [centralCharge_apply, Fintype.sum_eq_single k fun j n => ?_, coeff_X_add_C_pow] at z
    · simpa using z
    · rw [coeff_X_add_C_pow]; exact n.lt_or_gt.elim (by simp [ih j ·]) (by simp [Nat.choose_eq_zero_of_lt ·])
  refine ⟨c, p, fun v => ?_⟩
  obtain rfl | n := eq_or_ne v 0; exact ⟨0, by simp⟩
  obtain ⟨k, l⟩ := h (‖v‖⁻¹ • v) (by simp [norm_smul, n])
  rw [map_smul, abs_norm, norm_smul, norm_inv, norm_norm] at l
  exact ⟨k, by omega, ((lt_inv_mul_iff₀' (norm_pos_iff.2 n)).1 l).le⟩

structure Roots where
  γ : ℕ → unitInterval → ℂ
  continuous (l) : Continuous (γ l)
  ne (l t) : γ l t ≠ 0
  im (l t) : (γ l t).im ≤ 0
  zero (l) : γ l 0 = -I
  one (l) : (γ l 1).im = 0

def Roots.poly (R : Roots) (l : ℕ) (t : unitInterval) : ℂ[X] := ∏ k ∈ range l, (X + C (R.γ k t))

theorem Roots.poly_zero (R : Roots) (l) : R.poly l 0 = (X + C (-I)) ^ l := by simp [poly, R.zero]

theorem Roots.succ (R : Roots) (l t) : charge r (R.poly (l + 1) t) = step 0 (R.γ l t) (charge r (R.poly l t)) := by rw [step_centralCharge, poly, prod_range_succ]; rfl

theorem continuous_step {Y : Type*} [TopologicalSpace Y] {η : Y → ℝ} {γ : Y → ℂ} {z : Y → CentralCharge r} (a : Continuous η) (b : Continuous γ) (c : Continuous z) :
    Continuous fun y => step (η y) (γ y) (z y) := (c.clm_comp (continuous_quot.comp a)).add (b.smul c)

theorem Roots.continuous_centralCharge (R : Roots) (l) : Continuous fun t => charge r (R.poly l t) := by
  induction l with
  | zero => exact continuous_const (y := charge r 1)
  | succ l ih => simpa only [R.succ] using continuous_step continuous_const (R.continuous l) ih

theorem exists_roots (r : ℕ) : ∃ (R : Roots) (J : ℕ), r ≤ J ∧ (∀ t v, (charge r (R.poly J t) v).re = (charge r (R.poly J 0) v).re) ∧
    ∀ v, der v = 0 → (charge r (R.poly J 0) v).re = 0 → v = 0 := by
  obtain ⟨J, big, four⟩ : ∃ J > r, (-I) ^ J = 1 := ⟨4 * (r + 1), by omega, by rw [pow_mul, Even.neg_pow (by decide), I_pow_four, one_pow]⟩
  have J0 : 0 < J := by omega
  obtain ⟨ω, root, prod⟩ : ∃ ω : ℕ → ℂ, (∀ l, ω l ^ J = -1) ∧ ∀ x y, ∏ l ∈ range J, (x - ω l * y) = x ^ J + y ^ J := by
    obtain ⟨α, e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) J0
    have ζ := isPrimitiveRoot_exp J J0.ne'
    generalize cexp _ = z at ζ
    refine ⟨fun l => z ^ l * α, fun l => by rw [mul_pow, pow_right_comm, ζ.pow_eq_one, e]; simp, fun x y => ?_⟩
    simpa [eval_prod, mul_assoc] using congrArg (eval x) (X_pow_sub_C_eq_prod ζ J0 (α := α * y) (a := -y ^ J) (by simp [mul_pow, e])).symm
  have one (l) : normSq (ω l) = 1 := by rw [normSq_eq_norm_sq, (pow_eq_one_iff_of_nonneg (norm_nonneg (ω l)) J0.ne').1 (by simp [← norm_pow, root]), one_pow]
  have pos (t : unitInterval) : (1 + (t : ℂ) ^ J) ≠ 0 := by 
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_add, ofReal_ne_zero]; have := t.2.1; positivity
  have ne (l) (t : unitInterval) {u : ℂ} (e : u ^ J = 1) : u - ω l * t ≠ 0 := fun z => pos t (by rw [sub_eq_zero.1 z, mul_pow, root] at e; linear_combination -e)
  have ne₁ (l t) := ne l t (one_pow J)
  have ne₂ (l t) := ne l t (u := (-I) ^ 2) (by rw [pow_right_comm, four, one_pow])
  simp only [even_two.neg_pow, I_sq] at ne₂
  have im (l) (t : ℝ) : (I * (-1 - ω l * t) / (1 - ω l * t)).im = (t ^ 2 - 1) / normSq (1 - ω l * t) := by
    rw [div_im, ← sub_div]; congr 1
    have := one l; simp [normSq_apply] at this ⊢; linear_combination t ^ 2 * this
  let R : Roots := ⟨fun l t => I * (-1 - ω l * t) / (1 - ω l * t), fun l => .div₀ (by fun_prop) (by fun_prop) (ne₁ l), fun l t => by simp [ne₁, ne₂],
    fun l t => im l t ▸ div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (pow_le_one₀ t.2.1 t.2.2)) (normSq_nonneg _), by simp, fun l => by rw [im]; simp⟩
  refine ⟨R, J, big.le, fun t v => ?_, fun v d z => ?_⟩
  · have e : C (1 + (t : ℂ) ^ J) * R.poly J t = (X + C (-I)) ^ J + C ((t : ℂ) ^ J) * (X + C I) ^ J := Polynomial.funext fun x => by
      simp only [Roots.poly, eval_mul, eval_add, eval_C, eval_X, eval_pow, eval_prod]
      rw [← mul_pow, ← prod, ← one_pow J, ← prod, ← prod_mul_distrib]
      exact prod_congr rfl fun l _ => by rw [mul_add, mul_div_cancel₀ _ (ne₁ l t)]; ring
    simp only [centralCharge_apply, re_sum, re_mul_ofReal, R.poly_zero]
    refine sum_congr rfl fun k _ => congrArg (· * _) (mul_left_cancel₀ (a := 1 + t.1 ^ J) (mod_cast pos t) ?_)
    have c : ((X + C I) ^ J).coeff k = conj (((X + C (-I)) ^ J).coeff k) := by rw [coeff_X_add_C_pow, coeff_X_add_C_pow]; simp
    have := congrArg (fun p => (coeff p k).re) e
    simp only [coeff_add, coeff_C_mul, c, add_mul, one_mul, add_re, ← ofReal_pow, re_ofReal_mul, conj_re] at this ⊢; exact this
  · have h (k : Fin r) : v k.succ = 0 := by have := congrFun d k.castSucc; simp [der_apply] at this; exact this
    rw [R.poly_zero, centralCharge_apply, Fin.sum_univ_succ, coeff_X_add_C_pow] at z
    exact funext (Fin.cases (by simpa [h, four] using z) h)

end FormsAsCovers.Hall.Angles.Regular
