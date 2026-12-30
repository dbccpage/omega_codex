import Gln.AutomorphicForms.GeneralLinear.PrimePowerMeans.Means

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PlaceNormPrimePower
open GeneralLinearForms.PrimePowerMeans GeneralLinearForms.SatakeSystemBackground

theorem main : PlaceNormIsPrimePower := by
  intro F _ _ v
  have : NeZero v.asIdeal := ⟨v.ne_bot⟩
  have hp : (Ideal.absNorm (Ideal.under ℤ v.asIdeal)).Prime := Nat.absNorm_under_prime v.asIdeal
  have hu : ((Ideal.absNorm (Ideal.under ℤ v.asIdeal) : ℕ) : 𝓞 F) ∈ v.asIdeal := Int.absNorm_under_mem v.asIdeal
  generalize Ideal.absNorm (Ideal.under ℤ v.asIdeal) = p at hp hu
  have : Fact p.Prime := ⟨hp⟩
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨by
    refine hmax.eq_of_le (Ideal.IsPrime.under ℤ v.asIdeal).ne_top ?_
    rw [Ideal.span_singleton_le_iff_mem, Ideal.under_def, Ideal.mem_comap]
    simpa using hu⟩
  have h := Ideal.absNorm_eq_pow_inertiaDeg' v.asIdeal hp
  refine ⟨p, _, hp, Nat.pos_of_ne_zero fun h0 => ?_, ?_, h, hu⟩
  · rw [h0, pow_zero] at h
    have := HeightOneSpectrum.one_lt_absNorm v
    omega
  · exact Ideal.inertiaDeg_le_finrank (𝓞 F) ℚ F v.asIdeal (by simpa using hp.ne_zero)

end GeneralLinearForms.Proofs₂.PlaceNormPrimePower
