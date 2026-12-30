import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.Basis
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.CharacterCongruence
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime]

theorem T3a_powsub (ζ : ℂ_[l]) (hζ : ‖ζ‖ = 1) (m : ℕ) : ‖ζ ^ m - 1‖ ≤ ‖ζ - 1‖ := by
  cases m with
  | zero => simp
  | succ k =>
    have := T3a_geom ζ 1 1 hζ norm_one k
    rw [one_pow, one_pow, mul_one] at this; exact this

theorem norm_map_pow_sub_pow_le (hG1 : G1) (ν M : ℕ) (hν : 1 ≤ ν) (hνM : ν ≤ M) (σ : Au l)
    (hc : ‖chi σ - 1‖ ≤ ((l : ℝ) ^ ν)⁻¹) (z : ℂ_[l]) (hz : IsPrimitiveRoot z (l ^ (M + 1))) :
    ‖σ (z ^ l) - z ^ l‖ ≤ ‖z - 1‖ ^ l ^ (ν + 1) := by
  have hl0 : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  obtain ⟨n, hn⟩ := T3a_appr σ M
  obtain ⟨m, hm, -⟩ := T3a_n1 σ ν M n hν hνM hn hc
  have hy : (z ^ l) ^ l ^ M = 1 := by rw [← pow_mul, ← pow_succ', hz.pow_eq_one]
  have hz1 : ‖z‖ = 1 := by
    have := congrArg norm hz.pow_eq_one
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (pow_ne_zero _ hl0)).1 this
  rw [G0_A_chi σ M n _ hy hn, hm, pow_add, pow_one, pow_mul]
  have e1 : (z ^ l) * ((z ^ l) ^ l ^ ν) ^ m - z ^ l = z ^ l * (((z ^ l) ^ l ^ ν) ^ m - 1) := by ring
  rw [e1, norm_mul, norm_pow, hz1, one_pow, one_mul,
    show (z ^ l) ^ l ^ ν = z ^ l ^ (ν + 1) by rw [← pow_mul, ← pow_succ']]
  have hζ : ‖z ^ l ^ (ν + 1)‖ = 1 := by rw [norm_pow, hz1, one_pow]
  refine (T3a_powsub _ hζ m).trans ?_
  rcases Nat.lt_or_ge ν M with h | h
  · rw [T3a_Ppow hG1 M (ν + 1) (by omega) z hz]
  · have : ν = M := le_antisymm hνM h
    subst this
    rw [hz.pow_eq_one, sub_self, norm_zero]; positivity

end PadicSections.G.SectionDatumSenTheory
