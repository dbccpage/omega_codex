import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.Completeness

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact
open MvPowerSeries IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

instance instIsDomainMvPowerSeriesPadicInt : IsDomain (MvPowerSeries σ ℤ_[p]) := NoZeroDivisors.to_isDomain _

theorem padicInt_not_isUnit_iff_dvd {x : ℤ_[p]} : ¬ IsUnit x ↔ (p : ℤ_[p]) ∣ x := by
  rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.mem_nonunits, mem_nonunits_iff]

theorem toZMod_eq_zero_iff_dvd {x : ℤ_[p]} : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, mem_maximalIdeal, mem_nonunits_iff, padicInt_not_isUnit_iff_dvd]

theorem natCast_prime_mul_eq_C_mul (f : MvPowerSeries σ ℤ_[p]) :
    (p : MvPowerSeries σ ℤ_[p]) * f = C (p : ℤ_[p]) * f := by
  rw [← map_natCast (C (σ := σ) (R := ℤ_[p])) p]

theorem prime_dvd_iff_forall_dvd_coeff {f : MvPowerSeries σ ℤ_[p]} :
    (p : MvPowerSeries σ ℤ_[p]) ∣ f ↔ ∀ e, (p : ℤ_[p]) ∣ coeff e f := by
  constructor
  · rintro ⟨g, rfl⟩ e
    rw [natCast_prime_mul_eq_C_mul, coeff_C_mul]
    exact dvd_mul_right _ _
  · intro h
    choose c hc using h
    let c' : MvPowerSeries σ ℤ_[p] := c
    refine ⟨c', ?_⟩
    ext e
    rw [natCast_prime_mul_eq_C_mul, coeff_C_mul, hc e]
    rfl

theorem map_p_eq (f : MvPowerSeries σ ℤ_[p]) :
    map (PadicInt.toZMod (p := p)) f = 0 ↔ (p : MvPowerSeries σ ℤ_[p]) ∣ f := by
  rw [prime_dvd_iff_forall_dvd_coeff]
  constructor
  · intro h e
    have := congr(coeff e $h)
    rw [coeff_map, map_zero] at this
    exact toZMod_eq_zero_iff_dvd.mp this
  · intro h
    ext e
    rw [coeff_map, map_zero]
    exact toZMod_eq_zero_iff_dvd.mpr (h e)

theorem prime_natCast_mvPowerSeries : Prime (p : MvPowerSeries σ ℤ_[p]) := by
  refine ⟨?_, ?_, fun a b hab => ?_⟩
  · intro h
    have := congr(constantCoeff $h)
    simp only [map_natCast, map_zero] at this
    exact hp.out.ne_zero (by exact_mod_cast this)
  · intro h
    have := h.map (constantCoeff (σ := σ) (R := ℤ_[p]))
    rw [map_natCast] at this
    exact padicInt_not_isUnit_iff_dvd.mpr dvd_rfl this
  · have h0 : map (PadicInt.toZMod (p := p)) (a * b) = 0 := (map_p_eq _).mpr hab
    rw [map_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl ((map_p_eq _).mp h)
    · exact Or.inr ((map_p_eq _).mp h)

theorem seriesFactorial_primePowerFactor {n : ℕ} {f : MvPowerSeries (Fin n) ℤ_[p]} (hf : f ≠ 0) :
    ∃ (k : ℕ) (g : MvPowerSeries (Fin n) ℤ_[p]), f = (p : MvPowerSeries (Fin n) ℤ_[p]) ^ k * g ∧
      ¬ (p : MvPowerSeries (Fin n) ℤ_[p]) ∣ g := by
  obtain ⟨k, g, hg, he⟩ := WfDvdMonoid.max_power_factor hf (prime_natCast_mvPowerSeries (p := p)).irreducible
  exact ⟨k, g, he, hg⟩

end AbsoluteGrothendieck.WeightTowerSplitting.Fact
