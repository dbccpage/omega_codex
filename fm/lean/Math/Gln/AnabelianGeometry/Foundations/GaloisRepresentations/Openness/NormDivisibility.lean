import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Openness.RestrictionLifting
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.InertiaKernel.CongruenceContinuity

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

open B CurveTraceFormula GeometricTowerFields FunctionFieldLFunctionRoots

theorem exists_eq_prime_pow_mul_of_norm_le₂ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (ι : O →+* EllAdicAlgClosure l) (hι : Function.Injective ι)
    (hn : ∀ a, ‖ι a‖ ≤ 1) (a : O) (c : ℕ) (ha : ‖ι a‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ c) :
    ∃ b : O, a = (l : O) ^ c * b := by
  have hunit : ∀ u : Oˣ, ‖ι (u : O)‖ = 1 := by
    intro u
    have h1 : ‖ι (u : O)‖ * ‖ι ((u⁻¹ : Oˣ) : O)‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    have h2 := hn (u : O)
    have h3 := hn ((u⁻¹ : Oˣ) : O)
    nlinarith [norm_nonneg (ι (u : O)), norm_nonneg (ι ((u⁻¹ : Oˣ) : O))]
  by_cases ha0 : a = 0
  · exact ⟨0, by rw [ha0, mul_zero]⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hl0 : (l : O) ≠ 0 := by
    intro h
    have := congrArg ι h
    rw [map_natCast, map_zero] at this
    exact (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero) this
  obtain ⟨e, u', hu'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hl0 hϖ
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  set r := ‖ι ϖ‖ with hr
  have hϖ0 : ι ϖ ≠ 0 := by
    intro h; exact hϖ.ne_zero (hι (by rw [h, map_zero]))
  have hr0 : 0 < r := norm_pos_iff.mpr hϖ0
  have hlr : ‖(l : EllAdicAlgClosure l)‖ = r ^ e := by
    have := congrArg (fun x => ‖ι x‖) hu'
    simp only [map_natCast, map_mul, map_pow, norm_mul, norm_pow, hunit, one_mul] at this
    exact this
  have har : ‖ι a‖ = r ^ k := by
    rw [hu, map_mul, map_pow, norm_mul, norm_pow, hunit, one_mul]
  have hr1 : r < 1 := by
    have hlt := ellAdicAlgClosure_norm_prime_lt_one l
    rw [hlr] at hlt
    have hle : r ≤ 1 := hn ϖ
    rcases hle.lt_or_eq with h | h
    · exact h
    · rw [h, one_pow] at hlt; exact absurd hlt (lt_irrefl _)
  have hk : e * c ≤ k := by
    rw [har, hlr, ← pow_mul] at ha
    exact (pow_le_pow_iff_right_of_lt_one₀ hr0 hr1).mp ha
  refine ⟨u * ((u'⁻¹ : Oˣ) : O) ^ c * ϖ ^ (k - e * c), ?_⟩
  rw [hu, hu']
  have hk' : k = e * c + (k - e * c) := by omega
  conv_lhs => rw [hk', pow_add]
  rw [mul_pow, ← pow_mul]
  have hinv : ((u' : O) ^ c) * ((u'⁻¹ : Oˣ) : O) ^ c = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  linear_combination (↑u * ϖ ^ (e * c) * ϖ ^ (k - e * c)) * hinv.symm

end G
end PadicSections
