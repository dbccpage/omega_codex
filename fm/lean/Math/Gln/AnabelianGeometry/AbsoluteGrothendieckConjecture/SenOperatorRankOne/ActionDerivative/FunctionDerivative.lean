import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ActionDerivative.LogarithmicVectorField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative

open MvPowerSeries Finsupp Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt

noncomputable section

theorem rankOneBaseCp_iota_injective (p : ℕ) [Fact p.Prime] : Function.Injective (rankOneBaseCp p).ι := by
  show Function.Injective ((AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance.padicComplexGaloisData p).ιq.comp (PadicInt.Coe.ringHom (p := p)))
  rw [RingHom.coe_comp]
  exact (RingHom.injective _).comp fun a b h => Subtype.ext h

theorem iota_tendsto (p : ℕ) [Fact p.Prime] :
    Tendsto (rankOneBaseCp p).ι (𝓝[≠] 1) (𝓝[≠] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h := (rankOneBaseCp p).ι_cont.tendsto 1
    rw [map_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with a ha
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ha ⊢
    intro h
    exact ha (rankOneBaseCp_iota_injective p (by rw [h, map_one]))

theorem tendsto_coeff_binomialSubst_diffQuot (p : ℕ) [Fact p.Prime] (f : MvPowerSeries (Fin 1) ℂ_[p])
    (I : Fin 1 →₀ ℕ) :
    Tendsto (fun a : ℤ_[p] => ((rankOneBaseCp p).ι (a - 1))⁻¹ *
        coeff I (subst (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBaseCp p).ι a - 1) f - f))
      (𝓝[≠] 1) (𝓝 (coeff I (mulFormalLog * mulInvariantDerivation f))) := by
  have hD := hasCoeffwiseDerivAtOne_subst (rankOneBaseCp p).ι f I
  rw [hasDerivAt_iff_tendsto_slope, binomialSeriesExponentDeriv_pderiv (rankOneBaseCp p).ι] at hD
  refine (hD.comp (iota_tendsto p)).congr fun a => ?_
  simp only [Function.comp_apply, slope_def_module, smul_eq_mul, subst_B1 (rankOneBaseCp p).ι,
    map_sub, map_one, binomialSeriesFinOne_iota]

theorem binomialSubst_diffQuot_tendsto_deriv : binomialSubstDerivLimit := by
  intro p _ hp3 f I
  exact tendsto_coeff_binomialSubst_diffQuot p f I

end

end AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative
