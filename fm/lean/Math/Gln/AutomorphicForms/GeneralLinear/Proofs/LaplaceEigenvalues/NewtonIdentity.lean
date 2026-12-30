import Gln.AutomorphicForms.GeneralLinear.Proofs.LaplaceEigenvalues.CapelliCoefficients

open Complex Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LaplaceCasimirEigenvalue

theorem tri {M : Type} [AddCommMonoid M] (n : ℕ) (a : Fin n) (g : Fin n → M) :
    ∑ b, g b = g a + ∑ b, (if a < b then g b else 0) + ∑ b, (if b < a then g b else 0) := by
  have h : ∀ b, g b = (if a = b then g a else 0) + (if a < b then g b else 0) + (if b < a then g b else 0) := by
    intro b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, h.le.not_gt]
    · subst h; simp
    · simp [h, h.ne', h.le.not_gt]
  calc ∑ b, g b = ∑ b, ((if a = b then g a else 0) + (if a < b then g b else 0) + (if b < a then g b else 0)) :=
        Finset.sum_congr rfl fun b _ => h b
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem split {M : Type} [AddCommMonoid M] (n : ℕ) (F : Fin n → Fin n → M) :
    ∑ a, ∑ b, F a b = ∑ a, F a a + ∑ a, ∑ b with a < b, (F a b + F b a) := by
  have e : ∑ a, ∑ b, (if a < b then F b a else 0) = ∑ a, ∑ b, (if b < a then F a b else 0) := Finset.sum_comm
  simp only [Finset.sum_filter, Finset.sum_add_distrib]
  rw [e, ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => tri n a (F a)

theorem cc_eq (n : ℕ) (a : Fin n) : cc n a = -rho n a := by
  have h := rho_sum n
  rw [tri n a (rho n)] at h
  unfold cc
  linarith

theorem casimirShift_eq_neg_sum_rho_sq_div_two (n : ℕ) : rr n = -(∑ a, rho n a ^ 2) / 2 := by
  have h := split n fun a b => rho n a * rho n b
  rw [← Finset.sum_mul_sum, rho_sum, zero_mul] at h
  have h2 : ∑ a, ∑ b with a < b, (rho n a * rho n b + rho n b * rho n a) = 2 * rr n := by
    unfold rr
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h2] at h
  have h3 : ∑ a, rho n a * rho n a = ∑ a, rho n a ^ 2 := Finset.sum_congr rfl fun a _ => by ring
  rw [h3] at h
  linarith

theorem sq_sum (c : ℝ) (m : ℕ) : ∑ i ∈ Finset.range m, (c - i) ^ 2 =
    m * c ^ 2 - c * m * (m - 1) + (m - 1) * m * (2 * m - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem rho_sq (n : ℕ) : ∑ a, rho n a ^ 2 = ((n : ℝ) ^ 3 - n) / 12 := by
  unfold rho
  rw [Fin.sum_univ_eq_sum_range (fun i => (((n : ℝ) - 1) / 2 - (i : ℝ)) ^ 2) n, sq_sum]
  ring

theorem dif (n : ℕ) (W : Fin n → ℂ) : ∑ a, ∑ b with a < b, (W a - W b) = 2 * ∑ a, (rho n a : ℂ) * W a := by
  have c1 : ∀ a : Fin n, ((Finset.univ.filter fun b => a < b).card : ℂ) = (n : ℂ) - 1 - a.val := by
    intro a
    have : (Finset.univ.filter fun b => a < b) = Finset.Ioi a := by ext; simp
    rw [this, Fin.card_Ioi]
    have := a.2
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast; ring
  have c2 : ∀ a : Fin n, ((Finset.univ.filter fun b => b < a).card : ℂ) = a.val := by
    intro a
    have : (Finset.univ.filter fun b => b < a) = Finset.Iio a := by ext; simp
    rw [this, Fin.card_Iio]
  have e : ∑ a, ∑ b with a < b, W b = ∑ a, ∑ b with b < a, W a := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  simp only [Finset.sum_sub_distrib]
  rw [e]
  simp only [Finset.sum_const, nsmul_eq_mul, c1, c2]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [rho]
  push_cast
  ring

theorem es2 (z : ℂ) (l : Multiset ℂ) : (z ::ₘ l).esymm 2 = l.esymm 2 + z * l.sum := by
  rw [← es1]
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
    Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem newton (l : Multiset ℂ) : l.sum ^ 2 - 2 * l.esymm 2 = (l.map (· ^ 2)).sum := by
  induction l using Multiset.induction_on with
  | empty => simp [es 0 2 (by simp)]
  | cons z l ih => rw [es2, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]; ring

theorem fin (n : ℕ) (P Q : Fin n → Fin n → ℂ) (W : Fin n → ℂ) (φ e1 e2 s2 : ℂ) (hPQ : ∀ a, P a a = Q a a)
    (L1 : ∀ a b, P a b - P b a = W a - W b) (L2 : ∀ a b, Q a b = Q b a) (S : ∑ a, ∑ b, Q a b = e1 ^ 2 * φ)
    (C : ∑ a, ∑ b with a < b, (Q a b - P b a) + ∑ a, (cc n a : ℂ) * W a = (e2 - (rr n : ℂ)) * φ)
    (N : e1 ^ 2 - 2 * e2 = s2) : ∑ a, ∑ b, P a b = (s2 - ((n : ℂ) ^ 3 - n) / 12) * φ := by
  rw [split] at S ⊢
  have hP : ∑ a, ∑ b with a < b, (P a b + P b a) =
      2 * ∑ a, ∑ b with a < b, P b a + ∑ a, ∑ b with a < b, (W a - W b) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by linear_combination L1 a b
  have hQ : ∑ a, ∑ b with a < b, (Q a b + Q b a) = 2 * ∑ a, ∑ b with a < b, Q a b := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by linear_combination -L2 a b
  have hC : ∑ a, (cc n a : ℂ) * W a = -∑ a, (rho n a : ℂ) * W a := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [cc_eq]; push_cast; ring
  have hr : (rr n : ℂ) = -(((n : ℂ) ^ 3 - n) / 12) / 2 := by
    rw [casimirShift_eq_neg_sum_rho_sq_div_two, rho_sq]; push_cast; ring
  have hd : ∑ a, P a a = ∑ a, Q a a := Finset.sum_congr rfl fun a _ => hPQ a
  simp only [Finset.sum_sub_distrib] at C
  rw [hP, dif, hd]
  rw [hQ] at S
  rw [hC, hr] at C
  subst N
  linear_combination S - 2 * C

end GeneralLinearForms.Proofs₂.LaplaceCasimirEigenvalue
