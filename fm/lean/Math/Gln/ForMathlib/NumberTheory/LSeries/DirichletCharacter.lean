import Mathlib

noncomputable section
namespace AnalyticNumberTheory
open scoped Classical

def dirichletNatHom {r : ℕ} (χ : DirichletCharacter ℂ r) : ℕ →* ℂ := χ.toMonoidHom.comp (Nat.castRingHom (ZMod r)).toMonoidHom

def dirichletParity {r : ℕ} (χ : DirichletCharacter ℂ r) : ℤ := if χ (-1) = 1 then 0 else 1

def mulAtProductLevel {q₁ q : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (χ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (q₁ * q) :=
  DirichletCharacter.changeLevel (dvd_mul_right q₁ q) χ₁ *
    DirichletCharacter.changeLevel (dvd_mul_left q q₁) χ

lemma mulAtProductLevel_apply {q₁ q : ℕ} (χ₁ : DirichletCharacter ℂ q₁) (χ : DirichletCharacter ℂ q) (n : ℕ) :
    mulAtProductLevel χ₁ χ n = χ₁ n * χ n := by
  by_cases h : IsCoprime (n : ℤ) ((q₁ * q : ℕ) : ℤ)
  · have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ₁ (dvd_mul_right q₁ q) h
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ (dvd_mul_left q q₁) h
    simp only [Int.cast_natCast] at h1 h2
    rw [mulAtProductLevel, MulChar.mul_apply, h1, h2]
  · have h0 := (DirichletCharacter.apply_eq_zero_iff (mulAtProductLevel χ₁ χ) n).2 h
    simp only [Int.cast_natCast] at h0
    rw [h0]
    push_cast at h
    rw [IsCoprime.mul_right_iff, not_and_or] at h
    rcases h with h | h
    · have := (DirichletCharacter.apply_eq_zero_iff χ₁ n).2 h
      simp only [Int.cast_natCast] at this
      simp [this]
    · have := (DirichletCharacter.apply_eq_zero_iff χ n).2 h
      simp only [Int.cast_natCast] at this
      simp [this]

lemma apply_eq_of_mulAtProductLevel_eq_one {q₁ q : ℕ} {χ₁ : DirichletCharacter ℂ q₁} {χ : DirichletCharacter ℂ q}
    (h₁ : χ₁ ^ 2 = 1) (h : mulAtProductLevel χ₁ χ = 1) (n : ℕ) (hn : n.Coprime (q * q₁)) : χ n = χ₁ n := by
  have h2 := mulAtProductLevel_apply χ₁ χ n
  have hu : IsUnit ((n : ℕ) : ZMod (q₁ * q)) := by
    rw [ZMod.isUnit_iff_coprime, mul_comm]; exact hn
  rw [h, MulChar.one_apply hu] at h2
  rcases MulChar.isQuadratic_iff_sq_eq_one.2 h₁ n with h3 | h3 | h3 <;> rw [h3] at h2 ⊢
  · simp at h2
  · linear_combination -h2
  · linear_combination h2

end AnalyticNumberTheory
