import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.LocalEmbeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace GT
open San
theorem sanDom : SanDom := fun F _ _ => by
  refine ⟨⟨Measure.addHaar, D0 F, inferInstance, fd _⟩, fun μ μ' _ _ D D' hD hD' => ?_⟩
  have e : μ D = μ (D0 F) := hD.measure_eq (fd μ)
  obtain ⟨C, hC, hs⟩ := D0_compact (K := F)
  have hμ : μ ≠ 0 := fun h0 => by
    have := isOpen_univ.measure_pos μ Set.univ_nonempty
    simp [h0] at this
  refine ⟨pos_iff_ne_zero.2 (hD.measure_ne_zero hμ), e ▸ (measure_mono hs).trans_lt hC.measure_lt_top, fun f _ hf h => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : NNReal, μ' = c • μ := ⟨_, Measure.isAddLeftInvariant_eq_smul μ' μ⟩
  have h2 : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D' μ :=
    hD'.mono (Measure.absolutelyContinuous_isAddHaarMeasure μ μ')
  have h3 := hD.setIntegral_eq h2 (f := f) (by
    rintro ⟨y, a, rfl⟩ x
    exact hf a x)
  rw [hc, Measure.restrict_smul, integral_smul_nnreal_measure, ← h3, h, smul_zero]
theorem sanConst : SanConst := fun F _ _ χ h => by
  obtain ⟨⟨μ, D, hμ, hD⟩, h2⟩ := sanDom F
  obtain ⟨hp, ht, -⟩ := h2 μ μ D D hD hD
  refine h.ne (funext fun g => ?_)
  have h1 := h.cusp μ D hD g
  have e (x : Ad F) : GeneralLinearGroup.det (n x * g) = GeneralLinearGroup.det g := by
    rw [map_mul, show GeneralLinearGroup.det (n x) = 1 from Units.ext (by simp [n, det_fin_two]), one_mul]
  simp only [e, setIntegral_const, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (ENNReal.toReal_ne_zero.2 ⟨hp.ne', ht.ne⟩)
  · exact h1
end GT
