import Gln.AutomorphicForms.GeneralLinear.SymmetricFunctions.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShintaniRecursionProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions

section comb
variable {n : ℕ}

theorem twoRho_add₅ (l m : Fin n → ℤ) : twoRhoPairing (l + m) = twoRhoPairing l + twoRhoPairing m := by
  simp only [twoRhoPairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem sum_gt (a : Fin n) : ∑ b : Fin n, (if a < b then (1 : ℤ) else 0) = (n : ℤ) - 1 - a.val := by
  rw [Finset.sum_boole, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  have := a.isLt
  omega

theorem comb (I : Finset (Fin n)) :
    (2 * ((Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card : ℤ)) =
      I.card * ((n : ℤ) - I.card) + twoRhoPairing (fun j => if j ∈ I then 1 else 0) := by
  set χ : Fin n → ℤ := fun j => if j ∈ I then 1 else 0 with hχd
  have hχ : ∑ a, χ a = I.card := by simp [hχd, Finset.sum_boole]
  have hχ2 : ∀ a, χ a * χ a = χ a := fun a => by simp only [hχd]; split_ifs <;> simp
  have h1 : ((Finset.univ.filter fun x : Fin n × Fin n => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card : ℤ) =
      ∑ a, ∑ b, (if a < b then χ a else 0) - ∑ a, ∑ b, (if a < b then χ a * χ b else 0) := by
    rw [Finset.card_filter]
    push_cast
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hχd]
    by_cases h1 : a < b <;> by_cases h2 : a ∈ I <;> by_cases h3 : b ∈ I <;> simp [h1, h2, h3]
  have h2 : ∑ a, ∑ b, (if a < b then χ a else 0) = ∑ a : Fin n, χ a * ((n : ℤ) - 1 - a.val) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sum_gt a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  have h3 : 2 * ∑ a, ∑ b, (if a < b then χ a * χ b else 0) = (I.card : ℤ) * I.card - I.card := by
    have e1 : ∑ a, ∑ b, (if b < a then χ a * χ b else 0) = ∑ a, ∑ b, (if a < b then χ a * χ b else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mul_comm]
    have e2 : ∑ a, ∑ b, (if a = b then χ a * χ b else 0) = I.card := by
      rw [← hχ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hχ2]
    have e3 : (I.card : ℤ) * I.card = ∑ a, ∑ b, (if a < b then χ a * χ b else 0) +
        ∑ a, ∑ b, (if b < a then χ a * χ b else 0) + ∑ a, ∑ b, (if a = b then χ a * χ b else 0) := by
      rw [← hχ, Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne, h.not_gt]
      · simp [h]
      · simp [h, h.ne', h.not_gt]
    rw [e1, e2] at e3
    linarith
  have h4 : twoRhoPairing χ = 2 * ∑ a : Fin n, χ a * ((n : ℤ) - 1 - a.val) - ((n : ℤ) - 1) * I.card := by
    rw [← hχ, twoRhoPairing, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, h2, h4, mul_sub, h3]
  ring

theorem adj {l : Fin n → ℤ} (h : ¬ Antitone l) : ∃ i i' : Fin n, i.val + 1 = i'.val ∧ l i < l i' := by
  cases n with
  | zero => exact absurd (Subsingleton.antitone l) h
  | succ m =>
    rw [Fin.antitone_iff_succ_le] at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact ⟨i.castSucc, i.succ, by simp, hi⟩

end comb

section mat
variable {R : Type} [CommRing R] {n : ℕ}

def un (N : Matrix (Fin n) (Fin n) R) (h : N * N = 0) : GL (Fin n) R :=
  ⟨1 + N, 1 - N, by simp [add_mul, mul_sub, h], by simp [mul_add, sub_mul, h]⟩

theorem diagonalUnits_mul₆ (s t : Fin n → Rˣ) : dg (s * t) = dg s * dg t := Units.ext (by simp [dg])

theorem diagonal_conj_apply₅ (t : Fin n → Rˣ) (y : GL (Fin n) R) (a b) :
    (dg t * y * (dg t)⁻¹).val a b = (t a * (t b)⁻¹ : Rˣ) * y.val a b := by
  show (diagonal _ * y.val * diagonal _ : Matrix _ _ R) a b = _
  rw [mul_diagonal, diagonal_mul, Units.val_mul, mul_right_comm]

theorem unipotent_diagonal_conj₄ (t : Fin n → Rˣ) {y : GL (Fin n) R} (h : Uni y) : Uni (dg t * y * (dg t)⁻¹) := by
  intro a b hab
  rw [diagonal_conj_apply₅, h a b hab]
  split_ifs with e
  · subst e; simp
  · simp

end mat

end GeneralLinearForms.Proofs₂.ShintaniRecursionProof
