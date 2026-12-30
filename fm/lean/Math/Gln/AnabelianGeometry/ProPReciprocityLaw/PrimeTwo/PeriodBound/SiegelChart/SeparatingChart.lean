import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SiegelChart.ChangeOfChart
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SiegelChart.Existence
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SiegelChart.Interpolation
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ChartStatements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open MumfordTateTateForms.LG ProP.Family

theorem separatingChartExists (ι : ℂ ≃+* ℂ_[2]) : SeparatingChartExists ι := by
  intro l g _ Ω hl hg hΩ
  obtain ⟨K₀, C₀, _, roots, mem₀⟩ := Chart.exists_mem_domain hΩ (NeZero.pos (2 * l)) (NeZero.pos (32 * l))
  obtain ⟨Q₀, small, apart⟩ :=
    Chart.exists_distinct_residues ι (Chart.sheets_finite C₀ Ω) (Chart.primitiveAt_mem_sheets mem₀)
  obtain ⟨K, hK, fin, b, hb, dvd, le, Q, hQ⟩ := Chart.exists_ring_of_definition K₀ (NeZero.ne (2 * l)) Q₀
  obtain ⟨C₁, domain, primitive, sheets⟩ := Chart.exists_baseChange C₀ Ω le
  simp only [← hQ, ← primitive, ← sheets] at small apart
  obtain ⟨C, mem, subset, hy, ha⟩ := Chart.exists_change (domain.ge mem₀) Q fun x hx y hy e =>
    by_contra fun ne => Series.ne_zero_of_norm_eq_one (ι := ι.toRingHom) ((apart x hx).2 y hy ne)
      (sub_eq_zero.2 e)
  replace roots (ζ h) := hK (roots ζ h)
  obtain ⟨Φ, Z, hS, hF, -, -, hT, -, hΦ⟩ :=
    familyOfChart g l b K C hg.ne' Fact.out hl hb dvd fin roots ⟨Ω, mem⟩
  obtain ⟨w, rfl⟩ := (hS.rng.2 Ω).2 ⟨hΩ.1, by simp⟩
  have hw : w ∈ Φ.T := hT.ge mem
  have value (τ) (h : τ ∈ Φ.T) : Φ.a τ = Polynomial.aeval (Chart.primitiveAt C₁ (Z τ)) Q :=
    (hΦ τ h).2.trans (ha _)
  have sheet (τ) (h : τ ∈ LevelRing.Ovr Φ w) : Chart.primitiveAt C₁ (Z τ) ∈ Chart.sheets C₁ (Z w) := by
    rw [Chart.sheets, Chart.evalCoordinatesAt, ← hy, ← (hΦ w hw).1, ← h.2, (hΦ τ h.1).1, hy]
    exact Chart.primitiveAt_mem_sheets (subset (hT.le h.1))
  refine ⟨K, _, Φ, Z, hS, Chart.bas_of_fam hS hF roots, hF, w, hw, rfl, by rwa [value w hw], fun τ hτ => ?_⟩
  rw [value τ hτ.1]
  refine (apart _ (sheet τ hτ)).imp_right fun h τ' hτ' => ?_
  rw [value τ' hτ'.1]
  exact (eq_or_ne _ _).imp (congrArg (Polynomial.aeval · Q)) (h _ (sheet τ' hτ'))

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
