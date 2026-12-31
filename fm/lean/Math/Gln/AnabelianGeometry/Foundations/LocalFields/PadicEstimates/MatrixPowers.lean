import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicEstimates.MatrixBinomial
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

def OneAddPowPrimePowSubOne (D : Matrix n n ℂ_[l]) (i : ℕ) : Matrix n n ℂ_[l] := (1 + D) ^ (l ^ i) - 1

def MatrixLogApprox (D : Matrix n n ℂ_[l]) (i : ℕ) : Matrix n n ℂ_[l] :=
  (((l : ℂ_[l]) ^ i)⁻¹) • OneAddPowPrimePowSubOne D i

theorem prime_cast_real_pos : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos

theorem one_le_cast_prime : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le

theorem prime_cast_padicComplex_ne_zero : (l : ℂ_[l]) ≠ 0 := by
  intro h
  have := T6_A_normL (l := l)
  rw [h, norm_zero] at this
  exact (inv_pos.mpr (prime_cast_real_pos (l := l))).ne this

theorem oneAddPowPrimePowSubOne_succ (D : Matrix n n ℂ_[l]) (i : ℕ) :
    OneAddPowPrimePowSubOne D (i + 1) = (1 + OneAddPowPrimePowSubOne D i) ^ l - 1 := by
  unfold OneAddPowPrimePowSubOne
  rw [add_sub_cancel, pow_succ, pow_mul]

theorem T6_B_Ybd {D : Matrix n n ℂ_[l]} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ ((l : ℝ) ^ 2)⁻¹)
    (hD : EntriesNormLe₁₆ D δ) (i : ℕ) : EntriesNormLe₁₆ (OneAddPowPrimePowSubOne D i) (δ * ((l : ℝ) ^ i)⁻¹) := by
  have hl := prime_cast_real_pos (l := l)
  have hl1 := one_le_cast_prime (l := l)
  induction i with
  | zero => simpa [OneAddPowPrimePowSubOne] using hD
  | succ i ih =>
    set ε := δ * ((l : ℝ) ^ i)⁻¹ with hε
    have e0 : 0 ≤ ε := by positivity
    have eδ : ε ≤ δ := by
      rw [hε]; exact mul_le_of_le_one_right h0 (inv_le_one_of_one_le₀ (one_le_pow₀ hl1))
    have el : ε ≤ (l : ℝ)⁻¹ := by
      refine eδ.trans (h1.trans ?_)
      exact inv_anti₀ hl (by nlinarith)
    have e1 : ε ≤ 1 := el.trans (inv_le_one_of_one_le₀ hl1)
    rw [oneAddPowPrimePowSubOne_succ]
    have e : (1 + OneAddPowPrimePowSubOne D i) ^ l - 1 =
        ((1 + OneAddPowPrimePowSubOne D i) ^ l - 1 - (l : ℂ_[l]) • OneAddPowPrimePowSubOne D i) + (l : ℂ_[l]) • OneAddPowPrimePowSubOne D i := by
      abel
    have tgt : δ * ((l : ℝ) ^ (i + 1))⁻¹ = (l : ℝ)⁻¹ * ε := by rw [hε, pow_succ]; field_simp
    rw [e, tgt]
    refine T6_A_add (T6_A_mono (T6_A_binom ih e0 e1 l) ?_) ?_
    · rw [sq]; rw [mul_comm ((l:ℝ)⁻¹)]; exact mul_le_mul_of_nonneg_left el e0
    · have := T6_A_smul (l : ℂ_[l]) ih
      rwa [T6_A_normL] at this

end PadicSections.G.SectionDatumSenTheory
