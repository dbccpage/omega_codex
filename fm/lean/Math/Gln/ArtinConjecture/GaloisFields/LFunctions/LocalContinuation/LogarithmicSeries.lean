import Mathlib
set_option autoImplicit false
open Complex Filter Topology
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries

def NegLogOneSubFunction (z : ℂ) : ℂ := -log (1 - z)
def sg (b : Bool) : ℂ := if b then 1 else -1

theorem boolSign_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]

theorem hasSum_L {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun m : ℕ+ => z ^ (m : ℕ) / ((m : ℕ) : ℂ)) (NegLogOneSubFunction z) := by
  have h := Complex.hasSum_taylorSeries_neg_log' hz
  refine (Equiv.pnatEquivNat.symm.hasSum_iff (f := fun m : ℕ+ => z ^ (m : ℕ) / ((m : ℕ) : ℂ)) (a := NegLogOneSubFunction z)).1 ?_
  convert h using 2 with n
  all_goals first | rfl | simp [Equiv.pnatEquivNat, Nat.succPNat]

theorem one_sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [this] at hz; simp at hz

theorem exp_logSeries_eq_inv_one_sub₃ {z : ℂ} (hz : ‖z‖ < 1) : exp (NegLogOneSubFunction z) = (1 - z)⁻¹ := by
  rw [NegLogOneSubFunction, Complex.exp_neg, Complex.exp_log (one_sub_ne hz)]

theorem exp_neg_logSeries_eq_one_sub {z : ℂ} (hz : ‖z‖ < 1) : exp (-NegLogOneSubFunction z) = 1 - z := by
  rw [NegLogOneSubFunction, neg_neg, Complex.exp_log (one_sub_ne hz)]

theorem re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z).re := by
  have := Complex.re_le_norm z
  simp; linarith

theorem Lg_sq_eq_add_neg {z : ℂ} (hz : ‖z‖ < 1) : NegLogOneSubFunction (z ^ 2) = NegLogOneSubFunction z + NegLogOneSubFunction (-z) := by
  have hz' : ‖-z‖ < 1 := by simpa using hz
  have e : 1 - z ^ 2 = (1 - z) * (1 - -z) := by ring
  unfold NegLogOneSubFunction
  rw [e, (log_mul_eq_add_log_iff (one_sub_ne hz) (one_sub_ne hz')).2]
  · ring
  · have h1 := (abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_pos hz)))
    have h2 := (abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_pos hz')))
    rw [abs_lt] at h1 h2
    constructor <;> linarith [Real.pi_pos]

theorem hasSum_odd {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ+ => (if Odd (m : ℕ) then (1 : ℂ) else 0) * z ^ (m : ℕ) / ((m : ℕ) : ℂ))
      ((NegLogOneSubFunction z - NegLogOneSubFunction (-z)) / 2) := by
  have hz' : ‖-z‖ < 1 := by simpa using hz
  have key : (fun m : ℕ+ => (if Odd (m : ℕ) then (1 : ℂ) else 0) * z ^ (m : ℕ) / ((m : ℕ) : ℂ)) =
      fun m : ℕ+ => (z ^ (m : ℕ) / ((m : ℕ) : ℂ) - (-z) ^ (m : ℕ) / ((m : ℕ) : ℂ)) / 2 := by
    funext m
    rcases Nat.even_or_odd (m : ℕ) with h | h
    · have : ¬ Odd (m : ℕ) := Nat.not_odd_iff_even.2 h
      simp [this, neg_pow, h.neg_one_pow]
    · simp [h, neg_pow, h.neg_one_pow]; ring
  rw [key]
  exact ((hasSum_L hz).sub (hasSum_L hz')).div_const 2

section gen
variable {n n' : ℕ}
def SignedPowerSum (z : Fin n → ℂ) (s : Fin n → Bool) (m : ℕ) : ℂ := ∑ i, sg (s i) * z i ^ m

theorem hasSum_signedPowerSum_mul_div (z : Fin n → ℂ) (s : Fin n → Bool) (z' : Fin n' → ℂ) (s' : Fin n' → Bool)
    (h : ∀ i j, ‖z i * z' j‖ < 1) :
    HasSum (fun m : ℕ+ => SignedPowerSum z s m * SignedPowerSum z' s' m / ((m : ℕ) : ℂ))
      (∑ i, ∑ j, sg (s i) * sg (s' j) * NegLogOneSubFunction (z i * z' j)) := by
  have key : (fun m : ℕ+ => SignedPowerSum z s m * SignedPowerSum z' s' m / ((m : ℕ) : ℂ)) =
      fun m : ℕ+ => ∑ i, ∑ j, sg (s i) * sg (s' j) * ((z i * z' j) ^ (m : ℕ) / ((m : ℕ) : ℂ)) := by
    funext m
    simp only [SignedPowerSum, Finset.sum_mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [mul_pow]; ring
  rw [key]
  exact hasSum_sum fun i _ => hasSum_sum fun j _ => (hasSum_L (h i j)).mul_left _

theorem hasSum_odd_signedPowerSum_div (z : Fin n → ℂ) (s : Fin n → Bool) (h : ∀ i, ‖z i‖ < 1) :
    HasSum (fun m : ℕ+ => (if Odd (m : ℕ) then (1 : ℂ) else 0) * SignedPowerSum z s m / ((m : ℕ) : ℂ))
      (∑ i, sg (s i) * ((NegLogOneSubFunction (z i) - NegLogOneSubFunction (-z i)) / 2)) := by
  have key : (fun m : ℕ+ => (if Odd (m : ℕ) then (1 : ℂ) else 0) * SignedPowerSum z s m / ((m : ℕ) : ℂ)) =
      fun m : ℕ+ => ∑ i, sg (s i) * ((if Odd (m : ℕ) then (1 : ℂ) else 0) * z i ^ (m : ℕ) / ((m : ℕ) : ℂ)) := by
    funext m
    simp only [SignedPowerSum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [key]
  exact hasSum_sum fun i _ => (hasSum_odd (h i)).mul_left _

theorem tri (g : Fin n → Fin n → ℂ) (i j : Fin n) :
    (if i < j then g i j else 0) + (if j = i then g i j else 0) + (if j < i then g i j else 0) = g i j := by
  rcases lt_trichotomy i j with h | h | h
  · simp [h, ne_of_gt h, not_lt_of_gt h]
  · subst h; simp
  · simp [h, ne_of_lt h, not_lt_of_gt h]

theorem sum_sq_split (g : Fin n → Fin n → ℂ) (hg : ∀ i j, g i j = g j i) :
    ∑ i, ∑ j, g i j = ∑ i, g i i + 2 * ∑ p : {p : Fin n × Fin n // p.1 < p.2}, g p.1.1 p.1.2 := by
  have hsub : ∑ p : {p : Fin n × Fin n // p.1 < p.2}, g p.1.1 p.1.2 =
      ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp)
      (fun p : Fin n × Fin n => g p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type]
  have hlow : ∑ i, ∑ j, (if j < i then g i j else 0) = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hg]
  have hsplit : ∑ i, ∑ j, g i j = ∑ i, ∑ j, ((if i < j then g i j else 0) + (if j = i then g i j else 0) +
      (if j < i then g i j else 0)) := by
    simp only [tri]
  rw [hsplit, hsub]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hlow]; ring

def Gin (z : Fin n → ℂ) (s : Fin n → Bool) : ℂ :=
  (∏ i, (1 - sg (s i) * z i))⁻¹ * ∏ p : {p : Fin n × Fin n // p.1 < p.2},
    (if s p.1.1 = s p.1.2 then (1 - z p.1.1 * z p.1.2)⁻¹ else (1 - z p.1.1 * z p.1.2))

def Gsp (z : Fin n → ℂ) (s : Fin n → Bool) (z' : Fin n' → ℂ) (s' : Fin n' → Bool) : ℂ :=
  ∏ p : Fin n × Fin n', (if s p.1 = s' p.2 then (1 - z p.1 * z' p.2)⁻¹ else (1 - z p.1 * z' p.2))

theorem norm_mul_lt {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  calc ‖a‖ * ‖b‖ ≤ 1 * ‖b‖ := by gcongr
    _ < 1 := by simpa using hb

theorem exp_sign_mul_sign_mul_logSeries (b b' : Bool) {w : ℂ} (hw : ‖w‖ < 1) :
    exp (sg b * sg b' * NegLogOneSubFunction w) = if b = b' then (1 - w)⁻¹ else (1 - w) := by
  cases b <;> cases b' <;> simp [sg, exp_logSeries_eq_inv_one_sub₃ hw, exp_neg_logSeries_eq_one_sub hw]

theorem exp_inert (z : Fin n → ℂ) (s : Fin n → Bool) (h : ∀ i, ‖z i‖ < 1) :
    exp (∑ i, sg (s i) * ((NegLogOneSubFunction (z i) - NegLogOneSubFunction (-z i)) / 2) +
      (∑ i, ∑ j, sg (s i) * sg (s j) * NegLogOneSubFunction (z i * z j)) / 2) = Gin z s := by
  rw [sum_sq_split (fun i j => sg (s i) * sg (s j) * NegLogOneSubFunction (z i * z j)) (fun i j => by ring_nf)]
  have hd : ∀ i, sg (s i) * ((NegLogOneSubFunction (z i) - NegLogOneSubFunction (-z i)) / 2) + sg (s i) * sg (s i) * NegLogOneSubFunction (z i * z i) / 2 =
      NegLogOneSubFunction (sg (s i) * z i) := by
    intro i
    rw [boolSign_mul_self, ← sq, Lg_sq_eq_add_neg (h i)]
    cases s i <;> simp [sg] <;> ring
  have e : ∑ i, sg (s i) * ((NegLogOneSubFunction (z i) - NegLogOneSubFunction (-z i)) / 2) +
      (∑ i, sg (s i) * sg (s i) * NegLogOneSubFunction (z i * z i) + 2 * ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        sg (s p.1.1) * sg (s p.1.2) * NegLogOneSubFunction (z p.1.1 * z p.1.2)) / 2 =
      ∑ i, NegLogOneSubFunction (sg (s i) * z i) + ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        sg (s p.1.1) * sg (s p.1.2) * NegLogOneSubFunction (z p.1.1 * z p.1.2) := by
    rw [← Finset.sum_congr rfl fun i _ => hd i, Finset.sum_add_distrib, ← Finset.sum_div]; ring
  rw [e, Complex.exp_add, Complex.exp_sum, Complex.exp_sum, Gin, ← Finset.prod_inv_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have : ‖sg (s i) * z i‖ < 1 := by cases s i <;> simpa [sg] using h i
    exact exp_logSeries_eq_inv_one_sub₃ this
  · refine Finset.prod_congr rfl fun p _ => ?_
    exact exp_sign_mul_sign_mul_logSeries _ _ (norm_mul_lt (h _) (h _))

theorem exp_split (z : Fin n → ℂ) (s : Fin n → Bool) (z' : Fin n' → ℂ) (s' : Fin n' → Bool)
    (h : ∀ i j, ‖z i * z' j‖ < 1) :
    exp (∑ i, ∑ j, sg (s i) * sg (s' j) * NegLogOneSubFunction (z i * z' j)) = Gsp z s z' s' := by
  rw [Complex.exp_sum, Gsp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ => exp_sign_mul_sign_mul_logSeries _ _ (h i j)
end gen

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
