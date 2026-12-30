import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Legendre

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open MvPowerSeries Periods

theorem periodMapExists : PeriodMapExists := by
  intro p g _ K ε F P D hε hF
  obtain ⟨G, rfl⟩ := exists_mapLaw_eq integers_le_range hF
  have hG : IsIntegralLaw G := by
    convert @isOver_comap _ _ _ _ _ _ _ _ DivisionRing.toRatAlgebra _ hF
    exact SetLike.ext fun x => (and_iff_right x.2).symm
  obtain ⟨period, h, hadd, hsmul⟩ := exists_isLimit P D hG
  refine ⟨period, hadd, hsmul, h.legendre hG hε, fun σ s t hσ => h.gal hG hσ, fun σ t i hσ => ?_,
    fun φ M r s t hφ hM hr hst i => ?_⟩
  · rw [quasiLog_mapLaw]
    exact h.tendsto hG hσ t i
  choose ψ e using fun j => exists_map_eq integers_le_range (hφ j).2
  obtain rfl : (fun j => map (algebraMap K ℂ_[p]) (ψ j)) = φ := funext e
  have hψ : IsFormalPoint ψ := ⟨fun j => Subtype.ext (hφ j).1, fun j d => ((hφ j).2 d).2⟩
  refine h.natural hG hψ ((hM i).imp fun N hN d => ?_) hr hst
  change ‖algebraMap K ℂ_[p] (coeff d (subst ψ (G.quasiLog i) - ∑ j, M i j • G.quasiLog j))‖ ≤ N
  simpa only [quasiLog_mapLaw, ← map_subst hψ.hasSubst, map_sub, map_sum, coeff_smul, coeff_map,
    map_mul, IntermediateField.algebraMap_apply (x := M i _)] using hN d

end MainClauses.AnabelianReciprocity.ProP.Comparison
