import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumsVandermonde

namespace GeneralLinearForms.Proofs₂.SatakeMultisetRoots

theorem main : GeneralLinearForms.EisensteinSums.NthRootPowerSum := by
  intro f i z hf hi
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hf
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / f) with hζd
  rw [hζ.nthRoots_eq hw, Multiset.map_map]
  have e : ((Multiset.range f).map ((· ^ i) ∘ fun t => ζ ^ t * w)).sum
      = w ^ i * ∑ t ∈ Finset.range f, (ζ ^ i) ^ t := by
    rw [Finset.mul_sum]
    change _ = ((Multiset.range f).map _).sum
    congr 1
    apply Multiset.map_congr rfl
    intro t _
    simp only [Function.comp]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t i, mul_comm]
  rw [e]
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    have h1 : ζ ^ (f * c) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    rw [h1, Nat.mul_div_cancel_left c hf, ← hw, pow_mul]
    simp [mul_comm]
  · have h1 : ζ ^ i ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd i).1 h')
    rw [geom_sum_eq h1, ← pow_mul, mul_comm i f, pow_mul, hζ.pow_eq_one]
    simp

end GeneralLinearForms.Proofs₂.SatakeMultisetRoots
