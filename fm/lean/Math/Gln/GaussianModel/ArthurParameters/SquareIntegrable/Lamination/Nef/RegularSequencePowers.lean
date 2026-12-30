import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.LinearCombination

namespace ArthurParameters.Nef

open MvPolynomial Finset

variable {A σ : Type} [CommRing A] [Fintype σ] {s : σ → A} {t t' u : A} {Q : ℕ}

def Lifts (t : A) (s : σ → A) : Prop :=
  ∀ h : σ → A, ∑ j, s j * h j = 0 → ∃ P : σ → MvPolynomial σ A, ∑ j, (X j - C (s j)) * P j = 0 ∧ ∀ j, constantCoeff (P j) = t * h j

theorem Lifts.option (H : Lifts t s) (colon : ∀ a, u * a ∈ Ideal.span (.range s) → t' * a ∈ Ideal.span (.range s)) :
    Lifts (t * t') fun j : Option σ => j.elim u s := fun h z => by
  simp only [Fintype.sum_option, Option.elim] at z
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (colon (h none) (eq_neg_of_add_eq_zero_left z ▸
    neg_mem (sum_mem fun j _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩))))
  obtain ⟨P, a, b⟩ := H (fun j => t' * h j + u * c j) <| by
    trans t' * ∑ j, s j * h j + u * ∑ j, c j * s j
    · simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    · linear_combination t' * z + u * e
  refine ⟨fun j => j.elim (-∑ j, C (t * c j) * (X (some j) - C (s j))) fun j => rename some (P j) + C (t * c j) * (X none - C u), ?_, ?_⟩
  · refine .trans ?_ ((congrArg (rename some) a).trans (map_zero _))
    simp only [Fintype.sum_option, Option.elim, ← sum_neg_distrib, mul_sum, ← sum_add_distrib, map_sum]
    exact sum_congr rfl fun _ _ => by simp; ring
  · rintro (_ | j)
    · simp [mul_assoc, ← mul_sum, e]
    · simp [b]; ring

omit [Fintype σ] in
theorem mem_of_coeff {T : Set σ} {I : Ideal (MvPolynomial σ A)} (h : ∀ j ∈ T, X j ^ Q ∈ I) {G : MvPolynomial σ A}
    (z : ∀ μ : σ →₀ ℕ, (∀ j ∈ T, μ j < Q) → G.coeff μ = 0) : G ∈ I := by
  rw [G.as_sum]
  refine sum_mem fun μ m => ?_
  obtain ⟨j, i, l⟩ : ∃ j ∈ T, Q ≤ μ j := by simpa using mt (z μ) (mem_support_iff.1 m)
  exact I.mem_of_dvd ⟨monomial (μ - .single j Q) (G.coeff μ), by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 l)]⟩ (h j i)

theorem Lifts.exists_deep (h : Lifts t s) {G : MvPolynomial σ A} (z : eval s G = 0) (box : ∀ μ : σ →₀ ℕ, (∀ j, μ j < Q) → G.coeff μ = 0) (n : ℕ) :
    ∃ H : σ → MvPolynomial σ A, ∑ j, (X j - C (s j)) * H j = C (t ^ n) * G ∧ ∀ μ : σ →₀ ℕ, (∀ j, μ j < Q) → μ.degree < n → ∀ j, (H j).coeff μ = 0 := by
  classical
  induction n with
  | zero =>
    have (G : MvPolynomial σ A) : G - C (eval s G) ∈ Ideal.span (.range fun j => X j - C (s j)) := by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add _ _ a b => simpa only [map_add, add_sub_add_comm] using add_mem a b
      | mul_X G j a =>
        convert add_mem (Ideal.mul_mem_left _ (C (s j)) a) (Ideal.mul_mem_left _ G (Ideal.subset_span (Set.mem_range_self j))) using 1
        simp; ring
    obtain ⟨H, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (this G)
    exact ⟨H, by simpa [z, mul_comm] using e, by simp⟩
  | succ n ih =>
    obtain ⟨H, e, low⟩ := ih
    obtain ⟨S, mem⟩ := ((Finsupp.finite_of_degree_le (σ := σ) n).subset (t := {μ | (∀ j, μ j < Q) ∧ μ.degree = n}) fun _ h => h.2.le).exists_finset
    choose! P a b using fun μ (m : μ ∈ S) => h (fun j => (H j).coeff μ) <| by
      obtain ⟨l, rfl⟩ := (mem μ).1 m
      have (j : σ) : (X j * H j).coeff μ = 0 := by
        rw [coeff_X_mul', ite_eq_right_iff]
        refine fun m => low _ (fun i => (Nat.sub_le ..).trans_lt (l i)) ?_ j
        conv_rhs => rw [← Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 m)]
        simp
      simpa only [coeff_sum, sub_mul, coeff_sub, this, coeff_C_mul, box μ l, mul_zero, zero_sub, sum_neg_distrib, neg_eq_zero] using
        congrArg (fun G : MvPolynomial σ A => G.coeff μ) e
    refine ⟨fun j => C t * H j - ∑ μ ∈ S, monomial μ 1 * P μ j, ?_, fun ν l d j => ?_⟩
    · simp only [mul_sub _ (C t * _), sum_sub_distrib, mul_sum, mul_left_comm (X _ - _)]
      rw [sum_comm, sum_eq_zero (s := S) fun μ m => by rw [← mul_sum, a μ m, mul_zero], ← mul_sum, e, pow_succ, map_mul]; ring
    rw [coeff_sub, coeff_C_mul, coeff_sum, sum_congr rfl (g := fun μ => if μ = ν then t * (H j).coeff ν else 0), sum_ite_eq']
    · split_ifs with m
      · exact sub_self _
      · simp [low ν l (lt_of_le_of_ne (Nat.le_of_lt_succ d) fun e => m ((mem ν).2 ⟨l, e⟩))]
    intro μ m
    rw [coeff_monomial_mul']
    by_cases le : μ ≤ ν
    · obtain ⟨c, rfl⟩ := exists_add_of_le le
      obtain rfl : c = 0 := (Finsupp.degree_eq_zero_iff c).1 (by have := ((mem μ).1 m).2; rw [map_add] at d; omega)
      simpa [constantCoeff_eq] using b μ m j
    · simp [le, ne_of_not_le le]

theorem Lifts.mem (h : Lifts t s) {a : σ → A} (z : ∑ j, s j ^ Q * a j = 0) {i : σ} {I : Ideal A} (hI : ∀ j ≠ i, s j ^ Q ∈ I) :
    t ^ (Fintype.card σ * Q) * a i ∈ I := by
  classical
  have low {μ : σ →₀ ℕ} {j} (l : μ j < Q) (G : MvPolynomial σ A) : (X j ^ Q * G).coeff μ = 0 := by
    simp [X_pow_eq_monomial, coeff_monomial_mul', l.not_ge]
  obtain ⟨H, e, box⟩ := h.exists_deep (Q := Q) (G := ∑ j, X j ^ Q * C (a j)) (by simpa) (fun μ l => by simp only [coeff_sum, low (l _), sum_const_zero])
    (Fintype.card σ * Q)
  choose K hK using fun j => Ideal.mem_span_range_iff_exists_fun.1 (mem_of_coeff (T := .univ) (I := .span (.range (X · ^ Q))) (G := H j)
    (fun j _ => Ideal.subset_span ⟨j, rfl⟩) fun μ l => box μ (l · trivial) (by
      simpa [Finsupp.degree_eq_sum] using sum_lt_sum_of_nonempty ⟨i, mem_univ _⟩ fun j _ => l j trivial) j)
  let R (l) := C (t ^ (Fintype.card σ * Q)) * C (a l) - ∑ j, (X j - C (s j)) * K j l
  have : ∑ l, X l ^ Q * R l = 0 := by
    simp only [R, mul_sub (X _ ^ Q), sum_sub_distrib, mul_left_comm (X _ ^ Q)]
    rw [← mul_sum, ← e, sub_eq_zero]
    simp only [← hK, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have : R i ∈ I.comap (eval s) := mem_of_coeff (Q := Q) (T := {i}ᶜ) (by simpa) fun μ l => by
    have := congrArg (fun G : MvPolynomial σ A => G.coeff (.single i Q + μ)) this
    simp only [coeff_sum] at this
    rwa [Fintype.sum_eq_single i fun j n => low (by simpa [n] using l j n) _, X_pow_eq_monomial, coeff_monomial_mul, one_mul] at this
  simpa [R] using this

theorem Lifts.colon (h : Lifts t fun j : Option σ => j.elim u s) {a : A} (m : u ^ Q * a ∈ Ideal.span (.range (s · ^ Q))) :
    (t ^ (Fintype.card σ + 1)) ^ Q * a ∈ Ideal.span (.range (s · ^ Q)) := by
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  rw [← pow_mul, ← Fintype.card_option]
  exact h.mem (a := fun j => j.elim a (-c ·)) (i := none) (by simp [← e, mul_comm (c _)]) (Option.forall.2 ⟨(· rfl |>.elim), fun j _ => Ideal.subset_span ⟨j, rfl⟩⟩)

end ArthurParameters.Nef
