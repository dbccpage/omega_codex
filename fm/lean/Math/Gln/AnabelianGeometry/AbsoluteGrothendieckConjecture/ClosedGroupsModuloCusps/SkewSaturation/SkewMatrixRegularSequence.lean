import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation

theorem sa_contr {P : Type} [CommRing P] {R : ℕ} (ρ u : Fin R → P) (ε : Fin R → Fin R → P) (s : P)
    (hu : ∑ i, u i * ρ i = s) (hs : ∀ i j, ε i j = - ε j i)
    (h3 : ∀ i j k, ε i j * ρ k + ε j k * ρ i + ε k i * ρ j = 0) (i j : Fin R) :
    s * ε i j = (∑ k, ε i k * u k) * ρ j - (∑ k, ε j k * u k) * ρ i := by
  rw [← hu, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := h3 i j k
  rw [hs k i] at this
  linear_combination u k * this

theorem sum_mul_sum_skew_eq_zero {P : Type} [CommRing P] {R : ℕ} (d u : Fin R → P) (ε : Fin R → Fin R → P)
    (hd : ∀ j, ∑ i, d i * ε i j = 0) : ∑ i, d i * ∑ k, ε i k * u k = 0 := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => by rw [← Finset.sum_mul, hd, zero_mul]

theorem sa_alg {P : Type} [CommRing P] [IsDomain P] (O : Subring P) {R : ℕ} (s y : P) (hs0 : s ≠ 0) (hsO : s ∈ O)
    (hyO : y ∈ O) (reg : ∀ f ∈ O, ∀ g ∈ O, s * f = y * g → ∃ g' ∈ O, g = s * g')
    (ρ d u v : Fin R → P) (ε : Fin R → Fin R → P) (hρ : ∀ i, ρ i ∈ O) (huO : ∀ i, u i ∈ O) (hvO : ∀ i, v i ∈ O)
    (hε : ∀ i j, ε i j ∈ O) (hu : ∑ i, u i * ρ i = s) (hv : ∑ i, v i * ρ i = y) (hdρ : ∑ i, d i * ρ i = 0)
    (hs : ∀ i j, ε i j = - ε j i) (h3 : ∀ i j k, ε i j * ρ k + ε j k * ρ i + ε k i * ρ j = 0)
    (hd : ∀ j, ∑ i, d i * ε i j = 0)
    (hc : ∀ c ∈ O, ∀ A B : Fin R → P, (∀ i, A i ∈ O) → (∀ i, B i ∈ O) → (∀ i, y * A i - s * B i = c * ρ i) →
      ∑ i, d i * A i = 0 → ∃ c1 ∈ O, ∃ c2 ∈ O, c = s * c1 + y * c2) :
    ∃ w : Fin R → P, (∀ i, w i ∈ O) ∧ ∑ i, d i * w i = 0 ∧ ∀ i j, ε i j = w i * ρ j - w j * ρ i := by
  have hA := sa_contr ρ u ε s hu hs h3
  have hB := sa_contr ρ v ε y hv hs h3
  have hdA := sum_mul_sum_skew_eq_zero d u ε hd
  have hAO : ∀ i, ∑ k, ε i k * u k ∈ O := fun i => O.sum_mem fun k _ => O.mul_mem (hε i k) (huO k)
  have hBO : ∀ i, ∑ k, ε i k * v k ∈ O := fun i => O.sum_mem fun k _ => O.mul_mem (hε i k) (hvO k)
  obtain ⟨A, hAe⟩ : ∃ A : Fin R → P, ∀ i, ∑ k, ε i k * u k = A i := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hBe⟩ : ∃ B : Fin R → P, ∀ i, ∑ k, ε i k * v k = B i := ⟨_, fun _ => rfl⟩
  simp only [hAe, hBe] at hA hB hdA hAO hBO
  obtain ⟨D, hD⟩ : ∃ D : Fin R → P, ∀ i, y * A i - s * B i = D i := ⟨_, fun _ => rfl⟩
  have hDO : ∀ i, D i ∈ O := fun i => hD i ▸ O.sub_mem (O.mul_mem hyO (hAO i)) (O.mul_mem hsO (hBO i))
  have hDD : ∀ i j, D i * ρ j = D j * ρ i := fun i j => by
    rw [← hD, ← hD]; linear_combination s * hB i j - y * hA i j
  have h1 : ∀ i, s * D i = (∑ k, u k * D k) * ρ i := fun i => by
    rw [← hu, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by linear_combination u k * hDD i k
  have h2 : s * ∑ i, v i * D i = y * ∑ k, u k * D k := by
    rw [← hv, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by linear_combination v i * h1 i
  obtain ⟨c, hcO, hce⟩ := reg _ (O.sum_mem fun k _ => O.mul_mem (hvO k) (hDO k)) _
    (O.sum_mem fun k _ => O.mul_mem (huO k) (hDO k)) h2
  have h4 : ∀ i, y * A i - s * B i = c * ρ i := fun i =>
    mul_left_cancel₀ hs0 (by rw [hD, h1, hce, mul_assoc])
  obtain ⟨c1, hc1, c2, hc2, e⟩ := hc c hcO A B hAO hBO h4 hdA
  have h5 : ∀ i, ∃ w ∈ O, A i - c2 * ρ i = s * w := fun i =>
    reg (B i + c1 * ρ i) (O.add_mem (hBO i) (O.mul_mem hc1 (hρ i))) _
      (O.sub_mem (hAO i) (O.mul_mem hc2 (hρ i))) (by have := h4 i; rw [e] at this; linear_combination -this)
  choose w hwO hw using h5
  refine ⟨w, hwO, mul_left_cancel₀ hs0 ?_, fun i j => mul_left_cancel₀ hs0 ?_⟩
  · have : s * ∑ i, d i * w i = ∑ i, d i * A i - c2 * ∑ i, d i * ρ i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (-d i) * hw i
    rw [this, hdA, hdρ]; ring
  · rw [hA]; linear_combination ρ j * hw i - ρ i * hw j

end AbsoluteGrothendieck.ClosedSurfaceClasses.SkewSaturation
