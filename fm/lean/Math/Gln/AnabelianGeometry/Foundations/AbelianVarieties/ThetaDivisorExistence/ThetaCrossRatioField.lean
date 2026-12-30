import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaRatioUniqueness

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem theta_crossRatio_mem_iSup_pointField {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} {k : Type}
    [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (y₀ x₀ a b b₁ : T.M) :
    T.ϑ (y₀ + (a + b)) * T.ϑ (y₀ + b₁) / (T.ϑ (y₀ + b) * T.ϑ (y₀ + (a + b₁))) *
      (T.ϑ (x₀ + (a + b₁)) * T.ϑ (x₀ + b) / (T.ϑ (x₀ + (a + b)) * T.ϑ (x₀ + b₁))) ∈
      ⨆ j, T.fl (![y₀, x₀, a, b, b₁] j) := by
  obtain ⟨Q, hQ, hmem⟩ := (hT.o7 5 ![y₀, x₀, a, b, b₁]).1
  have hv : ∀ v : Fin 5 → ℤ, T.intLinearCombination v ![y₀, x₀, a, b, b₁] =
      v 0 • y₀ + v 1 • x₀ + v 2 • a + v 3 • b + v 4 • b₁ := by
    intro v; simp [ThetaVarietyData.intLinearCombination, Fin.sum_univ_five]
  have ht : ∀ v : Fin 5 → ℤ, T.ϑ (T.intLinearCombination v ![y₀, x₀, a, b, b₁]) =
      T.ϑ (T.intLinearCombination v ![y₀, x₀, a, b, b₁]) / (Q v : Ω) * (Q v : Ω) := fun v =>
    (div_mul_cancel₀ _ (Q v).ne_zero).symm
  have e1 : y₀ + (a + b) = T.intLinearCombination ![1, 0, 1, 1, 0] ![y₀, x₀, a, b, b₁] := by rw [hv]; simp; abel
  have e2 : y₀ + b₁ = T.intLinearCombination ![1, 0, 0, 0, 1] ![y₀, x₀, a, b, b₁] := by rw [hv]; simp
  have e3 : y₀ + b = T.intLinearCombination ![1, 0, 0, 1, 0] ![y₀, x₀, a, b, b₁] := by rw [hv]; simp
  have e4 : y₀ + (a + b₁) = T.intLinearCombination ![1, 0, 1, 0, 1] ![y₀, x₀, a, b, b₁] := by rw [hv]; simp; abel
  have f1 : x₀ + (a + b₁) = T.intLinearCombination ![0, 1, 1, 0, 1] ![y₀, x₀, a, b, b₁] := by rw [hv]; simp; abel
  have f2 : x₀ + b = T.intLinearCombination ![0, 1, 0, 1, 0] ![y₀, x₀, a, b, b₁] := by rw [hv]; simp
  have f3 : x₀ + (a + b) = T.intLinearCombination ![0, 1, 1, 1, 0] ![y₀, x₀, a, b, b₁] := by rw [hv]; simp; abel
  have f4 : x₀ + b₁ = T.intLinearCombination ![0, 1, 0, 0, 1] ![y₀, x₀, a, b, b₁] := by rw [hv]; simp
  have hq := hQ ![0, 1, 0, 0, 1] ![0, 0, 1, 0, 0] ![1, -1, 0, 0, 0] ![0, 0, 0, 1, -1]
  have s1 : (![0, 1, 0, 0, 1] + ![0, 0, 1, 0, 0] + ![1, -1, 0, 0, 0] + ![0, 0, 0, 1, -1] :
      Fin 5 → ℤ) = ![1, 0, 1, 1, 0] := by ext i; fin_cases i <;> rfl
  have s2 : (![0, 1, 0, 0, 1] + ![0, 0, 1, 0, 0] : Fin 5 → ℤ) = ![0, 1, 1, 0, 1] := by
    ext i; fin_cases i <;> rfl
  have s3 : (![0, 1, 0, 0, 1] + ![1, -1, 0, 0, 0] : Fin 5 → ℤ) = ![1, 0, 0, 0, 1] := by
    ext i; fin_cases i <;> rfl
  have s4 : (![0, 1, 0, 0, 1] + ![0, 0, 0, 1, -1] : Fin 5 → ℤ) = ![0, 1, 0, 1, 0] := by
    ext i; fin_cases i <;> rfl
  have s5 : (![0, 1, 1, 0, 1] + ![1, -1, 0, 0, 0] : Fin 5 → ℤ) =
      ![1, 0, 1, 0, 1] := by ext i; fin_cases i <;> rfl
  have s6 : (![0, 1, 1, 0, 1] + ![0, 0, 0, 1, -1] : Fin 5 → ℤ) =
      ![0, 1, 1, 1, 0] := by ext i; fin_cases i <;> rfl
  have s7 : (![1, 0, 0, 0, 1] + ![0, 0, 0, 1, -1] : Fin 5 → ℤ) =
      ![1, 0, 0, 1, 0] := by ext i; fin_cases i <;> rfl
  rw [s1, s2, s3, s4, s5, s6, s7] at hq
  have hq' : ((Q ![1, 0, 1, 1, 0] : Ω) * Q ![0, 1, 1, 0, 1] * Q ![1, 0, 0, 0, 1] *
      Q ![0, 1, 0, 1, 0]) = Q ![1, 0, 1, 0, 1] * Q ![0, 1, 1, 1, 0] * Q ![1, 0, 0, 1, 0] *
      Q ![0, 1, 0, 0, 1] := by
    have := congrArg (fun u : Ωˣ => (u : Ω)) hq
    simpa using this
  rw [e1, e2, e3, e4, f1, f2, f3, f4]
  set E := ⨆ j, T.fl (![y₀, x₀, a, b, b₁] j)
  set t : (Fin 5 → ℤ) → Ω := fun v => T.ϑ (T.intLinearCombination v ![y₀, x₀, a, b, b₁]) / (Q v : Ω) with htd
  have hE : ∀ v, t v ∈ E := fun v => hmem v
  rw [ht ![1, 0, 1, 1, 0], ht ![1, 0, 0, 0, 1], ht ![1, 0, 0, 1, 0], ht ![1, 0, 1, 0, 1],
    ht ![0, 1, 1, 0, 1], ht ![0, 1, 0, 1, 0], ht ![0, 1, 1, 1, 0], ht ![0, 1, 0, 0, 1]]
  have hQn : ((Q ![1, 0, 1, 0, 1] : Ω) * Q ![0, 1, 1, 1, 0] * Q ![1, 0, 0, 1, 0] *
      Q ![0, 1, 0, 0, 1]) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, Units.ne_zero, or_self, not_false_eq_true]
  have key : ∀ (A1 A2 A3 A4 B1 B2 B3 B4 q1 q2 q3 q4 r1 r2 r3 r4 : Ω),
      q1 * r1 * q2 * r2 = q4 * r3 * q3 * r4 → q4 * r3 * q3 * r4 ≠ 0 →
      A1 * q1 * (A2 * q2) / (A3 * q3 * (A4 * q4)) * (B1 * r1 * (B2 * r2) / (B3 * r3 * (B4 * r4))) =
        A1 * A2 * B1 * B2 * (A3 * A4 * B3 * B4)⁻¹ := by
    intro A1 A2 A3 A4 B1 B2 B3 B4 q1 q2 q3 q4 r1 r2 r3 r4 hqq hne
    have h1 : A1 * q1 * (A2 * q2) / (A3 * q3 * (A4 * q4)) * (B1 * r1 * (B2 * r2) / (B3 * r3 * (B4 * r4))) =
        A1 * A2 * B1 * B2 * (A3 * A4 * B3 * B4)⁻¹ * ((q1 * r1 * q2 * r2) * (q4 * r3 * q3 * r4)⁻¹) := by
      ring
    rw [h1, hqq, mul_inv_cancel₀ hne, mul_one]
  rw [key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq' hQn]
  exact E.mul_mem (E.mul_mem (E.mul_mem (E.mul_mem (hE _) (hE _)) (hE _)) (hE _))
    (E.inv_mem (E.mul_mem (E.mul_mem (E.mul_mem (hE _) (hE _)) (hE _)) (hE _)))

end PadicSections.G.Mv
