import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.UnitCriterionStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem norm_two_padicComplex_eq_one₂ (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) : ‖(2 : ℂ_[l])‖ = 1 := by
  have h := PadicComplex.norm_extends' (p := l) ((2 : ℕ) : ℚ_[l])
  have e : ((algebraMap ℚ_[l] (PadicAlgCl l) ((2 : ℕ) : ℚ_[l]) : ℂ_[l])) = ((2 : ℕ) : ℂ_[l]) := by
    rw [map_natCast]; exact PadicComplex.coe_natCast (p := l) 2
  rw [e] at h
  have e2 : ((2 : ℕ) : ℂ_[l]) = 2 := by norm_num
  rw [e2] at h
  rw [h]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hl)

theorem padicComplex_norm_add_le₂ {l : ℕ} [Fact l.Prime] {x y : ℂ_[l]} {δ : ℝ} (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) : ‖x + y‖ ≤ δ :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem padicComplex_norm_add_eq_one_of_near {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) {y₀ y₁ : ℂ_[l]} (h0 : ‖y₀‖ = 1) (h1 : ‖y₁ - y₀‖ < 1) :
    ‖y₁ + y₀‖ = 1 := by
  have e : y₁ + y₀ = (y₁ - y₀) + 2 * y₀ := by ring
  have h2 : ‖2 * y₀‖ = 1 := by rw [norm_mul, norm_two_padicComplex_eq_one₂ l hl, h0, one_mul]
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h2]; exact h1.ne), h2]
  exact max_eq_right h1.le

theorem norm_chord_slope_sub_pow_le {l : ℕ} [Fact l.Prime] (hl2 : l ≠ 2) (m : ℕ) {ρ : ℝ} (hl : ‖(l : ℂ_[l])‖ ≤ ρ)
    {x₀ y₀ x₁ y₁ x₀' y₀' x₁' y₁' : ℂ_[l]} (hx0 : ‖x₀‖ ≤ 1) (hy0 : ‖y₀‖ = 1) (hy0' : ‖y₀'‖ = 1) (hx1 : ‖x₁ - x₀‖ < 1)
    (hy1 : ‖y₁ - y₀‖ < 1) (hx1' : ‖x₁' - x₀'‖ < 1) (hy1' : ‖y₁' - y₀'‖ < 1) (a1 : ‖x₀' - x₀ ^ l ^ m‖ ≤ ρ) (a2 : ‖y₀' - y₀ ^ l ^ m‖ ≤ ρ)
    (a3 : ‖x₁' - x₁ ^ l ^ m‖ ≤ ρ) (a4 : ‖y₁' - y₁ ^ l ^ m‖ ≤ ρ) :
    ‖(x₁' - x₀') / (y₁' + y₀') - ((x₁ - x₀) / (y₁ + y₀)) ^ l ^ m‖ ≤ ρ := by
  have hB := padicComplex_norm_add_eq_one_of_near hl2 hy0 hy1
  have hB' := padicComplex_norm_add_eq_one_of_near hl2 hy0' hy1'
  have hBq : ‖(y₁ + y₀) ^ l ^ m‖ = 1 := by rw [norm_pow, hB, one_pow]
  have hB0 : y₁ + y₀ ≠ 0 := by intro h; rw [h, norm_zero] at hB; exact zero_ne_one hB
  have hB0' : y₁' + y₀' ≠ 0 := by intro h; rw [h, norm_zero] at hB'; exact zero_ne_one hB'
  have hBq0 : (y₁ + y₀) ^ l ^ m ≠ 0 := pow_ne_zero _ hB0
  have hy1n : ‖y₁‖ ≤ 1 := by
    have e : y₁ = (y₁ - y₀) + y₀ := by ring
    rw [e]; exact padicComplex_norm_add_le₂ hy1.le hy0.le
  have hA : ‖x₁' - x₀' - (x₁ - x₀) ^ l ^ m‖ ≤ ρ := by
    have e : x₁' - x₀' - (x₁ - x₀) ^ l ^ m = (x₁' - x₁ ^ l ^ m) + (-(x₀' - x₀ ^ l ^ m) +
        (((x₁ - x₀) + x₀) ^ l ^ m - (x₁ - x₀) ^ l ^ m - x₀ ^ l ^ m)) := by ring
    rw [e]
    refine padicComplex_norm_add_le₂ a3 (padicComplex_norm_add_le₂ (by rw [norm_neg]; exact a1) ?_)
    exact (norm_add_pow_prime_pow_sub_le₂ l m hx1.le hx0).trans hl
  have hBB : ‖(y₁ + y₀) ^ l ^ m - (y₁' + y₀')‖ ≤ ρ := by
    have e : (y₁ + y₀) ^ l ^ m - (y₁' + y₀') = ((y₁ + y₀) ^ l ^ m - y₁ ^ l ^ m - y₀ ^ l ^ m) +
        (-(y₁' - y₁ ^ l ^ m) + -(y₀' - y₀ ^ l ^ m)) := by ring
    rw [e]
    refine padicComplex_norm_add_le₂ ((norm_add_pow_prime_pow_sub_le₂ l m hy1n hy0.le).trans hl) (padicComplex_norm_add_le₂ ?_ ?_)
    · rw [norm_neg]; exact a4
    · rw [norm_neg]; exact a2
  rw [div_pow, div_sub_div _ _ hB0' hBq0, norm_div, norm_mul, hB', hBq, mul_one, div_one]
  have e : (x₁' - x₀') * (y₁ + y₀) ^ l ^ m - (y₁' + y₀') * (x₁ - x₀) ^ l ^ m =
      (x₁' - x₀') * ((y₁ + y₀) ^ l ^ m - (y₁' + y₀')) + (x₁' - x₀' - (x₁ - x₀) ^ l ^ m) * (y₁' + y₀') := by ring
  rw [e]
  refine padicComplex_norm_add_le₂ ?_ ?_
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx1'.le).trans hBB
  · rw [norm_mul, hB', mul_one]; exact hA

end PadicSections.G.LocalCurveModels
