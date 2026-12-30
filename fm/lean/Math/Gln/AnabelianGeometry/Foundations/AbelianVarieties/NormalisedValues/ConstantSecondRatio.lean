import Mathlib

noncomputable section

namespace PadicSections.G.QuadraticRecurrence

variable {Ω : Type} [Field Ω]

def HasConstantSecondRatio (u : ℕ → Ω) : Prop := ∃ g : Ω, ∀ s, u (s + 2) * u s = g * u (s + 1) ^ 2

theorem choose_two_mul (n : ℕ) : (n + 1).choose 2 * 2 = (n + 1) * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_mul, ih]
    ring

theorem seq_closed (u : ℕ → Ω) (g : Ω) (hnz : ∀ s, u s ≠ 0)
    (hr : ∀ s, u (s + 2) * u s = g * u (s + 1) ^ 2) :
    ∀ s, u s = u 0 * (u 1 / u 0) ^ s * g ^ (s.choose 2) := by
  have h0 := hnz 0
  have two : ∀ s, (u s = u 0 * (u 1 / u 0) ^ s * g ^ (s.choose 2)) ∧
      (u (s + 1) = u 0 * (u 1 / u 0) ^ (s + 1) * g ^ ((s + 1).choose 2)) := by
    intro s
    induction s with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp only [zero_add, pow_one, Nat.choose_succ_self, pow_zero, mul_one]
      field_simp
    | succ s ih =>
      refine ⟨ih.2, ?_⟩
      have e := hr s
      have hs := hnz s
      rw [ih.1] at e hs
      rw [ih.2] at e
      have hc1 : (s + 1 + 1).choose 2 = (s + 1).choose 2 + (s + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hc2 : (s + 1).choose 2 = s.choose 2 + s := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [hc1, hc2]
      rw [hc2] at e
      apply mul_right_cancel₀ hs
      rw [e]
      ring
  exact fun s => (two s).1

theorem pow_mul_pow_eq_of_constantSecondRatio (u : ℕ → Ω) (hnz : ∀ s, u s ≠ 0) (hu : HasConstantSecondRatio u) (E : ℕ) :
    u 1 ^ ((2 * E + 1) * (E + 1)) * u (2 * E + 1) ^ (E + 1) =
      u (E + 1) ^ (4 * E + 2) * u 0 ^ (2 * E ^ 2) := by
  obtain ⟨g, hg⟩ := hu
  have hc := seq_closed u g hnz hg
  set r := u 1 / u 0
  have e1 : u 1 = u 0 * r := by rw [hc 1]; simp
  have e2 := hc (2 * E + 1)
  have e3 := hc (E + 1)
  have k2 : (2 * E + 1).choose 2 = E * (2 * E + 1) := by
    have := choose_two_mul (2 * E)
    have h2 : (2 * E + 1).choose 2 * 2 = E * (2 * E + 1) * 2 := by rw [this]; ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) h2
  have k3 : (E + 1).choose 2 * (4 * E + 2) = E * (2 * E + 1) * (E + 1) := by
    have := choose_two_mul E
    have h2 : (E + 1).choose 2 * (4 * E + 2) = (E + 1).choose 2 * 2 * (2 * E + 1) := by ring
    rw [h2, this]; ring
  have hg3 : (g ^ ((E + 1).choose 2)) ^ (4 * E + 2) = (g ^ ((2 * E + 1).choose 2)) ^ (E + 1) := by
    rw [← pow_mul, ← pow_mul, k3, k2]
  rw [e1, e2, e3, mul_pow, mul_pow (u 0 * r ^ (E + 1)), hg3, mul_pow (u 0 * r ^ (2 * E + 1))]
  ring

theorem rc_mul (u v : ℕ → Ω) (hu : HasConstantSecondRatio u) (hv : HasConstantSecondRatio v) : HasConstantSecondRatio (fun s => u s * v s) := by
  obtain ⟨g, hg⟩ := hu
  obtain ⟨g', hg'⟩ := hv
  refine ⟨g * g', fun s => ?_⟩
  have := congrArg₂ (· * ·) (hg s) (hg' s)
  simp only at this ⊢
  linear_combination this

theorem rc_pow (u : ℕ → Ω) (hu : HasConstantSecondRatio u) (n : ℕ) : HasConstantSecondRatio (fun s => u s ^ n) := by
  obtain ⟨g, hg⟩ := hu
  refine ⟨g ^ n, fun s => ?_⟩
  simp only
  rw [← mul_pow, hg s, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]

theorem rc_geom (A B : Ω) : HasConstantSecondRatio (fun s => A * B ^ s) :=
  ⟨1, fun s => by ring⟩

theorem rc_inv (u : ℕ → Ω) (hu : HasConstantSecondRatio u) : HasConstantSecondRatio (fun s => (u s)⁻¹) := by
  obtain ⟨g, hg⟩ := hu
  refine ⟨g⁻¹, fun s => ?_⟩
  simp only
  rw [← mul_inv, hg s, mul_inv, inv_pow]

end PadicSections.G.QuadraticRecurrence
