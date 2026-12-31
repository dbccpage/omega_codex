import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.MaximalIdealPowers

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

theorem smodEq_iff_sub_mem_coeffFiltrationIdeal {x y : MvPowerSeries (Fin n) ℤ_[p]} {k : ℕ} :
    x ≡ y [SMOD (maximalIdeal (MvPowerSeries (Fin n) ℤ_[p]) ^ k • ⊤ :
      Submodule (MvPowerSeries (Fin n) ℤ_[p]) (MvPowerSeries (Fin n) ℤ_[p]))] ↔ x - y ∈ coeffFiltrationIdeal p n k := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, maximalIdeal_pow_eq_coeffFiltrationIdeal]

theorem padicInt_smodEq_iff_pow_dvd_sub₂ {x y : ℤ_[p]} {k : ℕ} :
    x ≡ y [SMOD (maximalIdeal ℤ_[p] ^ k • ⊤ : Submodule ℤ_[p] ℤ_[p])] ↔ (p : ℤ_[p]) ^ k ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

instance instIsHausdorffPadicPowerSeries : IsHausdorff (maximalIdeal (MvPowerSeries (Fin n) ℤ_[p])) (MvPowerSeries (Fin n) ℤ_[p]) where
  haus' x hx := by
    ext e
    have h : ∀ j, (p : ℤ_[p]) ^ j ∣ coeff e x := fun j => by
      have := (smodEq_iff_sub_mem_coeffFiltrationIdeal.mp (hx (j + e.degree))) e
      simpa using this
    have := IsHausdorff.haus' (I := maximalIdeal ℤ_[p]) (coeff e x)
      (fun j => padicInt_smodEq_iff_pow_dvd_sub₂.mpr (by simpa using h j))
    simpa using this

instance instIsPrecompletePadicPowerSeries : IsPrecomplete (maximalIdeal (MvPowerSeries (Fin n) ℤ_[p])) (MvPowerSeries (Fin n) ℤ_[p]) where
  prec' f hf := by
    have hc : ∀ e : Fin n →₀ ℕ, ∃ L : ℤ_[p], ∀ j, (p : ℤ_[p]) ^ j ∣ coeff e (f (j + e.degree)) - L := by
      intro e
      obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal ℤ_[p])
        (fun j => coeff e (f (j + e.degree))) (by
          intro a b hab
          rw [padicInt_smodEq_iff_pow_dvd_sub₂]
          have := (smodEq_iff_sub_mem_coeffFiltrationIdeal.mp (hf (show a + e.degree ≤ b + e.degree by omega))) e
          simpa [map_sub] using this)
      exact ⟨L, fun j => padicInt_smodEq_iff_pow_dvd_sub₂.mp (hL j)⟩
    choose L hL using hc
    let L' : MvPowerSeries (Fin n) ℤ_[p] := L
    refine ⟨L', fun k => smodEq_iff_sub_mem_coeffFiltrationIdeal.mpr fun e => ?_⟩
    by_cases hk : k ≤ e.degree
    · rw [show k - e.degree = 0 by omega, pow_zero]; exact one_dvd _
    · have := hL e (k - e.degree)
      rw [show k - e.degree + e.degree = k by omega] at this
      have h2 : coeff e (f k - L') = coeff e (f k) - L e := by rw [map_sub]; rfl
      rw [h2]; exact this

instance instIsAdicCompleteMvPowerSeriesPadicInt : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) ℤ_[p])) (MvPowerSeries (Fin n) ℤ_[p]) where

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
