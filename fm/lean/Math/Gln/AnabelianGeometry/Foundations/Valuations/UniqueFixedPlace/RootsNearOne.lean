import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.RootsNearOneLemmas

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem invariantRootNearOne_holds (r : ℕ) : InvariantRootNearOne E A r := by
  intro hAC hr hs g W hf _ u hgu hu
  have hr0 : 0 < r := hr.pos
  have hNZ : NeZero (r : A) := ⟨by
    intro h0; obtain ⟨s, hs⟩ := hs; rw [h0, zero_mul] at hs; exact zero_ne_one hs⟩
  have : IsSepClosed A := inferInstance
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A r
  obtain ⟨t0, ht0⟩ := IsAlgClosed.exists_pow_nat_eq u hr0
  have hvu : W.valuation u = 1 := by
    have := Valuation.map_one_add_of_lt _ hu
    rwa [add_sub_cancel] at this
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvu; exact zero_ne_one hvu
  have hprod : t0 ^ r - 1 = ∏ η ∈ Polynomial.nthRootsFinset r (1 : A), (t0 - η) := by
    have := congrArg (Polynomial.eval t0) (Polynomial.X_pow_sub_one_eq_prod hr0 hζ)
    simpa [Polynomial.eval_prod] using this
  obtain ⟨η, hηm, hηv⟩ : ∃ η ∈ Polynomial.nthRootsFinset r (1 : A),
      W.valuation (t0 - η) < 1 := by
    by_contra hc
    push Not at hc
    have h1 : 1 ≤ W.valuation (t0 ^ r - 1) := by
      rw [hprod, map_prod]; exact Finset.one_le_prod' hc
    rw [ht0] at h1
    exact absurd hu (not_lt.2 h1)
  have hη : η ^ r = 1 := (Polynomial.mem_nthRootsFinset hr0 (1 : A)).1 hηm
  have hη0 : η ≠ 0 := by
    intro h0; rw [h0, zero_pow hr.ne_zero] at hη; exact zero_ne_one hη
  have hvη : W.valuation η = 1 :=
    valuation_eq_one_of_pow_eq_one₅ W hr.ne_zero (by rw [← map_pow, hη, map_one])
  set t := t0 * η⁻¹ with htdef
  have htr : t ^ r = u := by rw [htdef, mul_pow, inv_pow, hη, inv_one, mul_one, ht0]
  have ht1 : W.valuation (t - 1) < 1 := by
    have e : t - 1 = η⁻¹ * (t0 - η) := by
      rw [htdef, mul_sub, inv_mul_cancel₀ hη0, mul_comm]
    rw [e, map_mul, map_inv₀, hvη, inv_one, one_mul]; exact hηv
  have ht0' : t ≠ 0 := by
    intro h0; rw [h0, zero_pow hr.ne_zero] at htr; exact hu0 htr.symm
  have hvt : W.valuation t = 1 :=
    valuation_eq_one_of_pow_eq_one₅ W hr.ne_zero (by rw [← map_pow, htr, hvu])
  have hgt1 : W.valuation (g t - 1) < 1 := by
    have := valuation_map_lt_one_of_fixes hf ht1
    rwa [map_sub, map_one] at this
  refine ⟨t, htr, ?_⟩
  by_contra hne
  set ω := g t * t⁻¹ with hωdef
  have hωr : ω ^ r = 1 := by
    rw [hωdef, mul_pow, ← map_pow, htr, hgu, inv_pow, htr, mul_inv_cancel₀ hu0]
  have hω1 : ω ≠ 1 := by
    intro h; apply hne; exact (mul_inv_eq_one₀ ht0').1 h
  have hv1 := valuation_one_sub_rootOfUnity_eq_one W r hr0 hs hωr hω1
  have e2 : (1 - ω) * t = t - g t := by
    rw [hωdef, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ ht0', mul_one]
  have hlt : W.valuation (t - g t) < 1 := by
    have e3 : t - g t = (t - 1) - (g t - 1) := by ring
    rw [e3]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ht1 hgt1)
  rw [← e2, map_mul, hv1, hvt, one_mul] at hlt
  exact lt_irrefl _ hlt

end G
end PadicSections
