import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Star.Basic

/-! The CHSH certificate cleared of its factor of one half. In particular the
two commutators enter as a difference. -/

namespace TFQM.BellSumOfSquares

variable {R : Type*} [Ring R]

def commutator (x y : R) : R := x * y - y * x
def anticommutator (x y : R) : R := x * y + y * x
def chsh (a₀ a₁ b₀ b₁ : R) : R := a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)

theorem chsh_square (a₀ a₁ b₀ b₁ : R)
    (ha₀ : a₀ * a₀ = 1) (ha₁ : a₁ * a₁ = 1)
    (hb₀ : b₀ * b₀ = 1) (hb₁ : b₁ * b₁ = 1)
    (h₀₀ : b₀ * a₀ = a₀ * b₀) (h₀₁ : b₀ * a₁ = a₁ * b₀)
    (h₁₀ : b₁ * a₀ = a₀ * b₁) (h₁₁ : b₁ * a₁ = a₁ * b₁) :
    chsh a₀ a₁ b₀ b₁ * chsh a₀ a₁ b₀ b₁ =
      4 - commutator a₀ a₁ * commutator b₀ b₁ := by
  let p := b₀ + b₁
  let q := b₀ - b₁
  have hpa₀ : p * a₀ = a₀ * p := by simp [p, add_mul, mul_add, h₀₀, h₁₀]
  have hpa₁ : p * a₁ = a₁ * p := by simp [p, add_mul, mul_add, h₀₁, h₁₁]
  have hqa₀ : q * a₀ = a₀ * q := by simp [q, sub_mul, mul_sub, h₀₀, h₁₀]
  have hqa₁ : q * a₁ = a₁ * q := by simp [q, sub_mul, mul_sub, h₀₁, h₁₁]
  change (a₀ * p + a₁ * q) * (a₀ * p + a₁ * q) = _
  calc
    _ = (a₀ * (p * a₀)) * p + (a₀ * (p * a₁)) * q +
          (a₁ * (q * a₀)) * p + (a₁ * (q * a₁)) * q := by noncomm_ring
    _ = p * p + q * q + (a₀ * a₁) * (p * q) + (a₁ * a₀) * (q * p) := by
      rw [hpa₀, hpa₁, hqa₀, hqa₁]
      simp only [← mul_assoc, ha₀, ha₁, one_mul]
      noncomm_ring
    _ = (b₀ * b₀ + b₁ * b₁) + (b₀ * b₀ + b₁ * b₁) +
          (a₀ * a₁) * ((b₀ * b₀ - b₁ * b₁) - commutator b₀ b₁) +
          (a₁ * a₀) * ((b₀ * b₀ - b₁ * b₁) + commutator b₀ b₁) := by
      dsimp [p, q, commutator]
      noncomm_ring
    _ = _ := by
      simp only [hb₀, hb₁, sub_self, zero_add, zero_sub]
      rw [show (4 : R) = (1 + 1) + (1 + 1) by norm_num]
      unfold commutator
      noncomm_ring

theorem pair_square_sum (x y : R) (hx : x * x = 1) (hy : y * y = 1) :
    anticommutator x y * anticommutator x y -
      commutator x y * commutator x y = 4 := by
  unfold anticommutator commutator
  calc
    _ = x * (y * y) * x + x * (y * y) * x +
        y * (x * x) * y + y * (x * x) * y := by noncomm_ring
    _ = _ := by simp only [hy, hx, mul_one]; norm_num

theorem chsh_sos [StarRing R] (a₀ a₁ b₀ b₁ : R)
    (ha₀ : a₀ * a₀ = 1) (ha₁ : a₁ * a₁ = 1)
    (hb₀ : b₀ * b₀ = 1) (hb₁ : b₁ * b₁ = 1)
    (sa₀ : star a₀ = a₀) (sa₁ : star a₁ = a₁)
    (sb₀ : star b₀ = b₀) (sb₁ : star b₁ = b₁)
    (h₀₀ : b₀ * a₀ = a₀ * b₀) (h₀₁ : b₀ * a₁ = a₁ * b₀)
    (h₁₀ : b₁ * a₀ = a₀ * b₁) (h₁₁ : b₁ * a₁ = a₁ * b₁) :
    2 * (8 - chsh a₀ a₁ b₀ b₁ * chsh a₀ a₁ b₀ b₁) =
      star (commutator a₀ a₁ - commutator b₀ b₁) *
          (commutator a₀ a₁ - commutator b₀ b₁) +
        anticommutator a₀ a₁ * anticommutator a₀ a₁ +
        anticommutator b₀ b₁ * anticommutator b₀ b₁ := by
  have cross (b : R) (h₀ : b * a₀ = a₀ * b) (h₁ : b * a₁ = a₁ * b) :
      Commute b (commutator a₀ a₁) := by
    show b * (a₀ * a₁ - a₁ * a₀) = (a₀ * a₁ - a₁ * a₀) * b
    simp only [mul_sub, sub_mul, ← mul_assoc, h₀, h₁]
    simp only [mul_assoc, h₀, h₁]
  have hc : Commute (commutator b₀ b₁) (commutator a₀ a₁) :=
    ((cross b₀ h₀₀ h₀₁).mul_left (cross b₁ h₁₀ h₁₁)).sub_left
      ((cross b₁ h₁₀ h₁₁).mul_left (cross b₀ h₀₀ h₀₁))
  have hs (x y : R) (hx : star x = x) (hy : star y = y) :
      star (commutator x y) = -(commutator x y) := by
    simp [commutator, star_mul, hx, hy]
  rw [chsh_square _ _ _ _ ha₀ ha₁ hb₀ hb₁ h₀₀ h₀₁ h₁₀ h₁₁,
    star_sub, hs _ _ sa₀ sa₁, hs _ _ sb₀ sb₁]
  symm
  calc
    _ = (anticommutator a₀ a₁ * anticommutator a₀ a₁ -
          commutator a₀ a₁ * commutator a₀ a₁) +
        (anticommutator b₀ b₁ * anticommutator b₀ b₁ -
          commutator b₀ b₁ * commutator b₀ b₁) +
        commutator a₀ a₁ * commutator b₀ b₁ +
        commutator b₀ b₁ * commutator a₀ a₁ := by noncomm_ring
    _ = _ := by
      rw [pair_square_sum _ _ ha₀ ha₁, pair_square_sum _ _ hb₀ hb₁, hc.eq,
        show (8 : R) = 4 + 4 by norm_num]
      noncomm_ring

end TFQM.BellSumOfSquares
