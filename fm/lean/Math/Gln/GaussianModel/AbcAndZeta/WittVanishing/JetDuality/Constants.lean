import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.Events
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Defs
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MetricLattice CatZeroCone WittJet

noncomputable section

namespace LocalComparison

structure Margins where
  b : ℕ
  n : ℕ
  a : ℕ
  ρ : ℕ
  σ : ℝ

def gridLevel (ρ i : ℕ) : ℝ := (2 * i - ρ ^ 2) / 2 ^ 31

theorem abs_gridLevel_le {ρ : ℕ} (i : Fin (ρ ^ 2)) : |gridLevel ρ i| ≤ ρ ^ 2 / 2 ^ 31 := by
  have le : (i : ℝ) ≤ ρ ^ 2 := mod_cast i.2.le
  rw [gridLevel, abs_le]
  constructor <;> linarith [i.1.cast_nonneg (α := ℝ)]

namespace Margins

variable (S : Margins)

def N : ℝ := S.σ / 2 ^ 30

def Δ : ℝ := S.σ / (5 * S.ρ)

abbrev margin : ℝ := S.b * (10 * S.Δ)

def relLowerBound : ℝ := (S.ρ ^ (10 * S.b))⁻¹

structure IsAdmissible (p : ℕ) : Prop where
  b_pos : 0 < S.b
  n_pos : 0 < S.n
  n_le : S.n ≤ S.a
  mul_le_ρ : 2 ^ 126 * (S.b * S.n) ^ 2 ≤ S.ρ
  le_σ : S.ρ ^ 3 * p ^ S.a ≤ S.σ
  σ_le : S.σ ≤ S.relLowerBound * p ^ (S.a + 1)

namespace IsAdmissible

variable {S} {p : ℕ} (h : S.IsAdmissible p)
include h

theorem one_le_b : (1 : ℝ) ≤ S.b := Nat.one_le_cast.2 h.b_pos

theorem one_le_n : (1 : ℝ) ≤ S.n := Nat.one_le_cast.2 h.n_pos

theorem mul_mul_le_ρ : 2 ^ 58 * (S.b * S.n : ℝ) ≤ S.ρ := mod_cast by
  grw [← h.mul_le_ρ, ← Nat.le_self_pow two_ne_zero]
  omega

theorem le_ρ : (2 ^ 58 : ℝ) ≤ S.ρ := by nlinarith [h.mul_mul_le_ρ, h.one_le_n, h.one_le_b]

theorem relLowerBound_pos : 0 < S.relLowerBound := inv_pos.2 (by positivity [h.le_ρ])

theorem mul_relLowerBound_le : S.ρ * S.relLowerBound ≤ 1 :=
  mul_inv_le_one_of_le₀ (mod_cast Nat.le_self_pow (by linarith [h.b_pos]) _) (by positivity)

theorem mul_σ_le : S.ρ * S.σ ≤ p ^ (S.a + 1) := by
    grw [h.σ_le, ← mul_assoc, h.mul_relLowerBound_le, one_mul]

theorem le_Δ : 24 * S.n * p ^ S.a ≤ S.Δ := by
  have le_sq : (120 * S.n : ℝ) ≤ S.ρ ^ 2 := by nlinarith [h.mul_mul_le_ρ, h.le_ρ, h.one_le_b]
  rw [Δ, le_div_iff₀ (by linarith [h.le_ρ])]
  calc (24 * S.n * p ^ S.a * (5 * S.ρ) : ℝ) = 120 * S.n * (S.ρ * p ^ S.a) := by ring
    _ ≤ S.ρ ^ 2 * (S.ρ * p ^ S.a) := by gcongr
    _ ≤ S.σ := h.le_σ.trans_eq' (by ring)

theorem pow_le_Δ : p ^ S.a ≤ S.Δ :=
  h.le_Δ.trans' (le_mul_of_one_le_left (by positivity) (by linarith [h.one_le_n]))

variable [NeZero p]

theorem one_le_Δ : 1 ≤ S.Δ := h.pow_le_Δ.trans' (mod_cast NeZero.one_le)

theorem σ_pos : 0 < S.σ := h.le_σ.trans_lt' (by positivity [h.le_ρ, NeZero.pos p])

theorem N_pos : 0 < S.N := div_pos h.σ_pos (by positivity)

theorem Δ_le_N : S.Δ ≤ S.N :=
  div_le_div_of_nonneg_left h.σ_pos.le (by positivity) (by linarith [h.le_ρ])

theorem margin_le_N : S.margin ≤ S.N := by
  have le : 2 ^ 31 * (S.b : ℝ) ≤ S.ρ := by nlinarith [h.mul_mul_le_ρ, h.one_le_n, h.one_le_b]
  calc S.margin = 2 ^ 31 * S.b / S.ρ * S.N := by simp only [margin, Δ, N]; field
    _ ≤ S.N := mul_le_of_le_one_left h.N_pos.le (div_le_one_of_le₀ le (by positivity))

theorem mul_add_le_pow_div_two : S.ρ * S.N + S.N ≤ p ^ (S.a + 1) / 2 := by
  grw [← h.mul_σ_le, N]
  nlinarith [h.le_ρ, h.σ_pos]

theorem relVal_iSup_step_le {L ι : Type*} [CompleteMetricLattice L] [Fintype ι]
    (card_le : Fintype.card ι ≤ S.b) {y : ι → RealFiltration L}
    (short : ∀ β, ‖y β‖ ^ 2 ≤ S.n * S.σ ^ 2) :
    relVal (⨆ β, (y β).step (p ^ (S.a + 1) / 2)) ⊥ ≤ S.relLowerBound := by
  have σ_pos := h.σ_pos
  have v_pos := h.relLowerBound_pos
  have p_pos := NeZero.pos p
  set v := S.relLowerBound
  have mul_le : 16 * (S.b * S.n : ℝ) ≤ S.ρ := by linarith [h.mul_mul_le_ρ, h.le_ρ]
  calc _ ≤ (∑ β, ‖y β‖ ^ 2) / (p ^ (S.a + 1) / 2 / 2) ^ 2 :=
        RealFiltration.relVal_iSup_step_le (by positivity)
    _ ≤ S.b * (S.n * (v * p ^ (S.a + 1)) ^ 2) / (p ^ (S.a + 1) / 2 / 2) ^ 2 := by
        grw [short, h.σ_le, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_le]
    _ = 16 * (S.b * S.n) * v * v := by field
    _ ≤ S.ρ * v * v := by grw [mul_le]
    _ ≤ v := by grw [h.mul_relLowerBound_le, one_mul]

end IsAdmissible

end Margins

end LocalComparison
