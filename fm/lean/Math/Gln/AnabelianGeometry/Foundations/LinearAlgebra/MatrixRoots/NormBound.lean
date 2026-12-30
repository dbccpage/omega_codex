import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.TargetDigitWords

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

private lemma norm_natCast_padicAlgCl_eq_padic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) n]
  exact PadicAlgCl.norm_extends p (n : ℚ_[p])

private lemma norm_p_padicAlgCl (p : ℕ) [Fact p.Prime] :
    ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [norm_natCast_padicAlgCl_eq_padic]; exact Padic.norm_p

private lemma norm_prime_pow_lt_norm_natCast (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : 1 ≤ n) :
    ‖(p : PadicAlgCl p)‖ ^ n < ‖(n : PadicAlgCl p)‖ := by
  rw [norm_natCast_padicAlgCl_eq_padic, norm_natCast_padicAlgCl_eq_padic, ← norm_pow]
  by_contra h0
  have h := not_lt.1 h0
  have h2 : ‖((n : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    rw [← Padic.norm_p_pow]
    simpa using h
  rw [Padic.norm_int_le_pow_iff_dvd] at h2
  have h3 : p ^ n ∣ n := by exact_mod_cast h2
  have h4 : p ^ n ≤ n := Nat.le_of_dvd (by omega) h3
  have h5 : n < p ^ n := Nat.lt_pow_self hp.out.one_lt
  omega

theorem hNorm_holds : PadicNormLevelBound := by
  intro p _
  have hpr : p.Prime := Fact.out
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := by
    rw [norm_p_padicAlgCl]; exact inv_pos.2 (by exact_mod_cast hpr.pos)
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [norm_p_padicAlgCl]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hpr.one_lt)
  refine ⟨hp0, hp1, fun R' m => ⟨R'.factorial + R' * m, fun ka hka r' hr' => ?_⟩⟩
  have hf : ‖(p : PadicAlgCl p)‖ ^ r'.factorial < ‖(r'.factorial : PadicAlgCl p)‖ :=
    norm_prime_pow_lt_norm_natCast p _ (Nat.factorial_pos r')
  have hle : r'.factorial + m * r' ≤ ka := by
    have e1 := Nat.factorial_le hr'
    have e2 := Nat.mul_le_mul_left m hr'
    have e3 := Nat.mul_comm R' m
    omega
  rw [norm_pow, norm_pow, ← pow_mul]
  calc ‖(p : PadicAlgCl p)‖ ^ ka ≤ ‖(p : PadicAlgCl p)‖ ^ (r'.factorial + m * r') :=
        pow_le_pow_of_le_one (norm_nonneg _) hp1.le hle
    _ = ‖(p : PadicAlgCl p)‖ ^ r'.factorial * ‖(p : PadicAlgCl p)‖ ^ (m * r') := pow_add _ _ _
    _ < ‖(r'.factorial : PadicAlgCl p)‖ * ‖(p : PadicAlgCl p)‖ ^ (m * r') :=
        mul_lt_mul_of_pos_right hf (pow_pos hp0 _)

end WordOperatorStatements
end G
end PadicSections
