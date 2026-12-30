import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Components

namespace AbsoluteGrothendieck.DiscClassDeformation.ComponentNorms
open AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem norm_natCast_eq_one_of_not_dvd_of_norm_prime (np : ‖(p : CC)‖ = (p : ℝ)⁻¹) (n : ℕ) (hn : ¬ p ∣ n) : ‖(n : CC)‖ = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hn
  have hg := Nat.gcd_eq_gcd_ab p n
  rw [hc.gcd_eq_one] at hg
  have h1 : (1 : CC) = (p : CC) * ((p.gcdA n : ℤ) : CC) + (n : CC) * ((p.gcdB n : ℤ) : CC) := by
    have := congrArg (fun z : ℤ => (z : CC)) hg
    push_cast at this
    exact this
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hA := IsUltrametricDist.norm_intCast_le_one CC (p.gcdA n)
  have hB := IsUltrametricDist.norm_intCast_le_one CC (p.gcdB n)
  have hN := IsUltrametricDist.norm_natCast_le_one CC n
  have key : (1 : ℝ) ≤ max (‖(p : CC)‖ * ‖((p.gcdA n : ℤ) : CC)‖) (‖(n : CC)‖ * ‖((p.gcdB n : ℤ) : CC)‖) := by
    have := IsUltrametricDist.norm_add_le_max ((p : CC) * ((p.gcdA n : ℤ) : CC)) ((n : CC) * ((p.gcdB n : ℤ) : CC))
    rw [← h1, norm_one, norm_mul, norm_mul] at this
    exact this
  refine le_antisymm hN ?_
  rcases le_max_iff.mp key with h | h
  · exfalso
    rw [np] at h
    have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    nlinarith [norm_nonneg ((p.gcdA n : ℤ) : CC)]
  · nlinarith [norm_nonneg ((p.gcdB n : ℤ) : CC), norm_nonneg (n : CC)]

theorem extendsPadicNorm_of_norm_prime_eq_inv (np : ‖(p : CC)‖ = (p : ℝ)⁻¹) : extendsPadicNorm CC p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    by_cases hd : p ∣ n
    · obtain ⟨k, rfl⟩ := hd
      have hk0 : 0 < k := Nat.pos_of_mul_pos_left hn0
      have hk : k < p * k := by
        have := hp.out.one_lt
        nlinarith
      rw [Nat.cast_mul, norm_mul, np, ih k hk]
      push_cast
      rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
      push_cast
      ring
    · rw [norm_natCast_eq_one_of_not_dvd_of_norm_prime np n hd, (padicNorm.nat_eq_one_iff n).mpr hd]
      simp
