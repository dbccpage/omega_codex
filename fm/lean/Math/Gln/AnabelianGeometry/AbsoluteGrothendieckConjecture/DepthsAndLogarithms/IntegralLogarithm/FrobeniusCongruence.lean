import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.IntegralLogarithm.FrobeniusModPrime
namespace AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
open MvPowerSeries

variable (p : ℕ) [Fact p.Prime]

theorem subst_frobenius_eq_pow_mul_one_add_prime_mul {h : ℕ} (f : MvPowerSeries (Fin h) ℤ_[p]) (hf : constantCoeff f = 1) :
    ∃ g : MvPowerSeries (Fin h) ℤ_[p], constantCoeff g = 0 ∧
      f.subst (fun i : Fin h => ((1 + X i : MvPowerSeries (Fin h) ℤ_[p]) ^ p - 1)) =
        f ^ p * (1 + (p : MvPowerSeries (Fin h) ℤ_[p]) * g) := by
  obtain ⟨D, hD⟩ : ∃ D, D =
      f.subst (fun i : Fin h => ((1 + X i : MvPowerSeries (Fin h) ℤ_[p]) ^ p - 1)) - f ^ p :=
    ⟨_, rfl⟩
  have hD0 : D.map PadicInt.toZMod = 0 := by
    rw [hD, map_sub, map_subst_one_add_X_pow_sub_one, subst_zmod, map_pow, sub_self]
  have hc : ∀ n, ∃ c : ℤ_[p], coeff n D = p * c := by
    intro n
    have hm : coeff n D ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      rw [RingHom.mem_ker]
      have := congrArg (coeff n) hD0
      simpa [coeff_map] using this
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    exact ⟨c, by rw [← hc, mul_comm]⟩
  choose c hc using hc
  obtain ⟨E, hE⟩ : ∃ E : MvPowerSeries (Fin h) ℤ_[p], ∀ n, coeff n E = c n := ⟨c, fun _ => rfl⟩
  have hpC : (p : MvPowerSeries (Fin h) ℤ_[p]) = C (p : ℤ_[p]) := (map_natCast C p).symm
  have hDE : D = (p : MvPowerSeries (Fin h) ℤ_[p]) * E := by
    ext n
    rw [hc n, hpC, coeff_C_mul, hE]
  have hc0 : c 0 = 0 := by
    have e := hc 0
    rw [coeff_zero_eq_constantCoeff_apply, hD, map_sub, constantCoeff_subst_one_add_X_pow_sub_one, map_pow, hf,
      one_pow, sub_self] at e
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact (mul_eq_zero.mp e.symm).resolve_left hp0
  obtain ⟨v, hv⟩ : ∃ v, f ^ p * v = 1 :=
    (isUnit_iff_constantCoeff.mpr (by simp [hf])).exists_right_inv
  refine ⟨v * E, ?_, ?_⟩
  · rw [map_mul, ← coeff_zero_eq_constantCoeff_apply E, hE, hc0, mul_zero]
  · linear_combination hD.symm.trans hDE -
      (p : MvPowerSeries (Fin h) ℤ_[p]) * E * hv

end AbsoluteGrothendieck.ConfigurationProductFibres.IntegralLogarithm₂
