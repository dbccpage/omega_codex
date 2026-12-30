import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] {B : Type} [Field B] [Algebra (Qb p) B] {ν : AbsoluteValue B ℝ}

def normalizedFactorProd (x : B) (l : List (Qb p)) : B := (l.map (normalizedFactor x)).prod

theorem normalizedFactorProd_nil (x : B) : normalizedFactorProd x ([] : List (Qb p)) = 1 := rfl
theorem normalizedFactorProd_cons (x : B) (z : Qb p) (t : List (Qb p)) : normalizedFactorProd x (z :: t) = normalizedFactor x z * normalizedFactorProd x t := by
  simp [normalizedFactorProd]
theorem normalizedFactorProd_append (x : B) (s t : List (Qb p)) : normalizedFactorProd x (s ++ t) = normalizedFactorProd x s * normalizedFactorProd x t := by
  simp [normalizedFactorProd]

theorem val_normalizedFactorProd_le_pow (h : NormalizedValueCondition p ν) {x : B} {R : ℝ} (hR : 1 ≤ R) (hx : ν x ≤ R) (l : List (Qb p)) :
    ν (normalizedFactorProd x l) ≤ R ^ l.length := by
  induction l with
  | nil => simp [normalizedFactorProd_nil]
  | cons z t ih =>
    rw [normalizedFactorProd_cons, map_mul, List.length_cons, pow_succ']
    exact mul_le_mul (val_normalizedFactor_le h hR hx z) ih (ν.nonneg _) (by linarith)

theorem pow_le_val_normalizedFactorProd {x : B} {r : ℝ} (hr : 0 ≤ r) (l : List (Qb p)) (hl : ∀ z ∈ l, r ≤ ν (normalizedFactor x z)) :
    r ^ l.length ≤ ν (normalizedFactorProd x l) := by
  induction l with
  | nil => simp [normalizedFactorProd_nil]
  | cons z t ih =>
    rw [normalizedFactorProd_cons, map_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hl z (List.mem_cons_self)) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (pow_nonneg hr _) (ν.nonneg _)

theorem val_normalizedFactorProd_eq_one {x : B} (l : List (Qb p)) (hl : ∀ z ∈ l, ν (normalizedFactor x z) = 1) : ν (normalizedFactorProd x l) = 1 := by
  induction l with
  | nil => simp [normalizedFactorProd_nil]
  | cons z t ih =>
    rw [normalizedFactorProd_cons, map_mul, hl z (List.mem_cons_self), ih fun y hy => hl y (List.mem_cons_of_mem _ hy), mul_one]

theorem val_normalizedFactorProd_le_mul_pow (h : NormalizedValueCondition p ν) {x : B} {R s : ℝ} (hR : 1 ≤ R) (hx : ν x ≤ R) (hs : 0 ≤ s) (l : List (Qb p)) {z : Qb p}
    (hz : z ∈ l) (hzs : ν (normalizedFactor x z) ≤ s) : ν (normalizedFactorProd x l) ≤ s * R ^ l.length := by
  have hR0 : 0 ≤ R := by linarith
  induction l with
  | nil => simp at hz
  | cons y t ih =>
    rw [normalizedFactorProd_cons, map_mul, List.length_cons, pow_succ]
    rcases List.mem_cons.1 hz with rfl | hz'
    · calc ν (normalizedFactor x z) * ν (normalizedFactorProd x t) ≤ s * R ^ t.length := mul_le_mul hzs (val_normalizedFactorProd_le_pow h hR hx t) (ν.nonneg _) hs
        _ ≤ s * (R ^ t.length * R) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg hR0 _) hR) hs
    · calc ν (normalizedFactor x y) * ν (normalizedFactorProd x t) ≤ R * (s * R ^ t.length) :=
          mul_le_mul (val_normalizedFactor_le h hR hx y) (ih hz') (ν.nonneg _) hR0
        _ = s * (R ^ t.length * R) := by ring

end

section
variable {p : ℕ} [Fact p.Prime]

def h6n (z : Qb p) : (Qb p)[X] := C (centreScale z) * (X - C z)
def listPolynomial (l : List (Qb p)) : (Qb p)[X] := (l.map h6n).prod
def h6I (f : (Qb p)[X]) : Prop := ∀ i, ‖f.coeff i‖ ≤ 1

theorem listPolynomial_cons (z : Qb p) (t : List (Qb p)) : listPolynomial (z :: t) = h6n z * listPolynomial t := by simp [listPolynomial]

theorem h6I_mul {f g : (Qb p)[X]} (hf : h6I f) (hg : h6I g) : h6I (f * g) := fun i => by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

theorem h6I_n (z : Qb p) : h6I (h6n z) := fun i => by
  have hm : (0 : ℝ) < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [h6n, coeff_C_mul, norm_mul, norm_centreScale, inv_mul_le_iff₀ hm, mul_one, coeff_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
  · rw [coeff_X]; split_ifs <;> simp
  · rw [norm_neg, coeff_C]; split_ifs <;> simp

theorem h6I_g (l : List (Qb p)) : h6I (listPolynomial l) := by
  induction l with
  | nil => intro i; simp only [listPolynomial, List.map_nil, List.prod_nil, coeff_one]; split_ifs <;> simp
  | cons z t ih => rw [listPolynomial_cons]; exact h6I_mul (h6I_n z) ih

theorem natDegree_listPolynomial_le (l : List (Qb p)) : (listPolynomial l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [listPolynomial]
  | cons z t ih =>
    rw [listPolynomial_cons, List.length_cons]
    have h1 : (h6n z).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le z)
    exact natDegree_mul_le.trans (by omega)

variable {B : Type} [Field B] [Algebra (Qb p) B]

theorem aeval_eq_normalizedFactor (x : B) (z : Qb p) : aeval x (h6n z) = normalizedFactor x z := by simp [h6n, normalizedFactor]

theorem aeval_listPolynomial (x : B) (l : List (Qb p)) : aeval x (listPolynomial l) = normalizedFactorProd x l := by
  induction l with
  | nil => simp [listPolynomial, normalizedFactorProd_nil]
  | cons z t ih => rw [listPolynomial_cons, normalizedFactorProd_cons, map_mul, aeval_eq_normalizedFactor, ih]

theorem h6_fac (f : (Qb p)[X]) : f ≠ 0 → ∃ (μ : Qb p) (l : List (Qb p)), μ ≠ 0 ∧ f = C μ * listPolynomial l ∧ l.length = f.natDegree := by
  refine h4_ind (fun f => f ≠ 0 → ∃ (μ : Qb p) (l : List (Qb p)), μ ≠ 0 ∧ f = C μ * listPolynomial l ∧ l.length = f.natDegree)
    (fun a ha => ⟨a, [], fun h0 => ha (by rw [h0, C_0]), by simp [listPolynomial], by simp⟩) (fun z Q ih hne => ?_) f
  have hQ : Q ≠ 0 := right_ne_zero_of_mul hne
  obtain ⟨μ, l, hμ, e, hl⟩ := ih hQ
  refine ⟨μ * (centreScale z)⁻¹, z :: l, mul_ne_zero hμ (inv_ne_zero (centreScale_ne_zero z)), ?_, ?_⟩
  · have hc : (C (centreScale z)⁻¹ : (Qb p)[X]) * C (centreScale z) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ (centreScale_ne_zero z), C_1]
    rw [listPolynomial_cons, h6n, C_mul]
    conv_lhs => rw [e]
    linear_combination (-(C μ * (X - C z) * listPolynomial l)) * hc
  · rw [List.length_cons, hl, natDegree_mul (X_sub_C_ne_zero z) hQ, natDegree_X_sub_C, add_comm]

theorem h6_fac_le {f : (Qb p)[X]} {μ : Qb p} {l : List (Qb p)} (e : f = C μ * listPolynomial l) (i : ℕ) : ‖f.coeff i‖ ≤ ‖μ‖ := by
  rw [e, coeff_C_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h6I_g l i)

end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
