import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.DescentStep
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LegendreSpecialization

variable {K : Type} [Field K]

theorem plucker₂ (l m : Fin 4 → K) : (l 2 * m 1 - l 1 * m 2) * (l 3 * m 0 - l 0 * m 3) -
    (l 3 * m 1 - l 1 * m 3) * (l 2 * m 0 - l 0 * m 2) = -((l 0 * m 1 - l 1 * m 0) * (l 2 * m 3 - l 3 * m 2)) := by
  ring

theorem descent [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (n : ℕ) : ∀ (A B : K[X]), max A.natDegree B.natDegree ≤ n →
    IsCoprime A B → ∀ (l m : Fin 4 → K), (∀ i j, i ≠ j → l i * m j - l j * m i ≠ 0) →
    (∀ i, ∃ S, C (l i) * A + C (m i) * B = S ^ 2) → A.natDegree = 0 ∧ B.natDegree = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hAB l m hl hsq
  by_cases h0 : n = 0
  · subst h0
    exact ⟨Nat.le_zero.mp (le_of_max_le_left hn), Nat.le_zero.mp (le_of_max_le_right hn)⟩
  obtain ⟨U, hU⟩ := hsq 0
  obtain ⟨W, hW⟩ := hsq 1
  have hD0 : l 0 * m 1 - l 1 * m 0 ≠ 0 := hl 0 1 (by decide)
  have hUW : IsCoprime U W := by
    have hX := cop_comb hAB _ _ _ _ hD0
    rw [hU, hW] at hX
    exact (IsCoprime.pow_iff two_pos two_pos).mp hX
  obtain ⟨s2, r2, hs2, hr2, es2, er2, ⟨G2, hG2⟩, ⟨H2, hH2⟩⟩ := step h2 hUW l m _ rfl hD0 hU hW 2
    (hl 0 2 (by decide)) (hl 2 1 (by decide)) (hsq 2)
  obtain ⟨s3, r3, hs3, hr3, es3, er3, ⟨G3, hG3⟩, ⟨H3, hH3⟩⟩ := step h2 hUW l m _ rfl hD0 hU hW 3
    (hl 0 3 (by decide)) (hl 3 1 (by decide)) (hsq 3)
  have h23 := hl 2 3 (by decide)
  have hq : (s2 * r3) ^ 2 - (s3 * r2) ^ 2 ≠ 0 := by
    intro h
    have : (l 0 * m 1 - l 1 * m 0) ^ 2 * ((s2 * r3) ^ 2 - (s3 * r2) ^ 2) =
        -((l 0 * m 1 - l 1 * m 0) * (l 2 * m 3 - l 3 * m 2)) := by
      rw [← plucker₂]; linear_combination (r3 ^ 2 * (l 0 * m 1 - l 1 * m 0)) * es2 + (l 2 * m 1 - l 1 * m 2) * er3
        - (r2 ^ 2 * (l 0 * m 1 - l 1 * m 0)) * es3 - (l 3 * m 1 - l 1 * m 3) * er2
    rw [h, mul_zero, eq_comm, neg_eq_zero] at this
    rcases mul_eq_zero.mp this with h' | h'
    · exact hD0 h'
    · exact h23 h'
  have hm1 : s2 * r3 - s3 * r2 ≠ 0 := fun e => hq (by linear_combination (s2 * r3 + s3 * r2) * e)
  have hp1 : s2 * r3 + s3 * r2 ≠ 0 := fun e => hq (by linear_combination (s2 * r3 - s3 * r2) * e)
  have hsr : ∀ {s r : K}, s ≠ 0 → r ≠ 0 → s * -r - s * r ≠ 0 := by
    intro s r hs hr e
    have : 2 * (s * r) = 0 := by linear_combination -e
    rcases mul_eq_zero.mp this with h' | h'
    · exact h2 h'
    · exact mul_ne_zero hs hr h'
  have hl' := pw ![s2, s2, s3, s3] ![r2, -r2, r3, -r3] (hsr hs2 hr2) hm1
    (fun e => hp1 (by simp at e; linear_combination -e)) (fun e => hp1 (by simp at e; linear_combination e))
    (fun e => hm1 (by simp at e; linear_combination -e)) (hsr hs3 hr3)
  have hdU : 2 * U.natDegree ≤ n := by
    rw [← natDegree_pow, ← hU]; exact (deg_comb A B _ _).trans hn
  have hdW : 2 * W.natDegree ≤ n := by
    rw [← natDegree_pow, ← hW]; exact (deg_comb A B _ _).trans hn
  obtain ⟨dU, dW⟩ := ih (max U.natDegree W.natDegree) (by omega) U W le_rfl hUW _ _ hl' (by
    intro i
    match i with
    | 0 => exact ⟨G2, hG2⟩
    | 1 => exact ⟨H2, hH2⟩
    | 2 => exact ⟨G3, hG3⟩
    | 3 => exact ⟨H3, hH3⟩)
  rw [eq_C_of_natDegree_eq_zero dU] at hU
  rw [eq_C_of_natDegree_eq_zero dW] at hW
  have eA : C (l 0 * m 1 - l 1 * m 0) * A = C (m 1 * U.coeff 0 ^ 2 - m 0 * W.coeff 0 ^ 2) := by
    simp only [map_sub, map_mul, map_pow]; linear_combination C (m 1) * hU - C (m 0) * hW
  have eB : C (l 0 * m 1 - l 1 * m 0) * B = C (l 0 * W.coeff 0 ^ 2 - l 1 * U.coeff 0 ^ 2) := by
    simp only [map_sub, map_mul, map_pow]; linear_combination C (l 0) * hW - C (l 1) * hU
  have fA := congrArg natDegree eA
  have fB := congrArg natDegree eB
  rw [natDegree_C_mul hD0, natDegree_C] at fA fB
  exact ⟨fA, fB⟩

end PadicSections.G.LegendreSpecialization
