import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.MeanUnderIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.CrossPairing
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

theorem ArtinGalois.AuxiliaryFactorMean.parameterMean_holds : ArtinGalois.AuxiliaryFactorMean.MeanInsideLineIntegral := by
  unfold ArtinGalois.AuxiliaryFactorMean.MeanInsideLineIntegral
  intro B c W hW
  have hM : MeanValueSeriesProperties.Mono := ArtinGalois.MeanValueTheory.mono_holds
  refine ⟨1, 0, one_pos, fun i _ => ?_⟩
  intro Y l M a₀ Θ h hY hl hs _ ha hΘ _ hh hm hb
  have hι : 0 < W.ι i := div_pos one_pos (Real.log_pos (by linarith [hW.T1 i]))
  exact ArtinGaloisProofs.MeanCrossBound.mean_u hM hW i volume
    (a := fun t : ℝ => sh a₀ ((3 * W.ι i : ℝ) + t * I))
    (C := fun t : ℝ => (Y : ℂ) ^ ((3 * W.ι i : ℝ) + t * I) * kk ((3 * W.ι i : ℝ) + t * I))
    (ArtinGaloisProofs.MeanCrossBound.integrable_cpow_mul_kk hY (by linarith))
    (fun p => ((Continuous.const_cpow (by fun_prop)
      (Or.inl (ArtinGaloisProofs.FactorAbsoluteConvergence.cast_nm_ne_zero hM hW.pl p))).measurable.const_mul (a₀ p)))
    hl hs (fun t p => by
      rw [ArtinGaloisProofs.FactorAbsoluteConvergence.norm_sh hM hW.pl]
      refine mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [ArtinGaloisProofs.FactorAbsoluteConvergence.two_le_nm₂ hM hW.pl p]) ?_)
      simp
      linarith)
    ha hΘ hh hm hb _

theorem ArtinGalois.AuxiliaryFactorMean.crossEq_holds : ArtinGalois.AuxiliaryFactorMean.CrossEq := by
  unfold ArtinGalois.AuxiliaryFactorMean.CrossEq
  intro c B W hW
  have hM : MeanValueSeriesProperties.Mono := ArtinGalois.MeanValueTheory.mono_holds
  obtain ⟨T₀, hT⟩ := ArtinGaloisProofs.FactorAbsoluteConvergence.dat_small hW one_pos
  refine ⟨1, T₀, one_pos, fun i hi => ?_⟩
  obtain ⟨hL, hd⟩ := hT i hi
  intro a₀ cf gs ha hcf hgs
  have hι : 0 < W.ι i := div_pos one_pos (by linarith)
  exact ArtinGaloisProofs.MeanCrossBound.cross_eq hM hW (by linarith : (0 : ℝ) ≤ 1 * W.𝓛 i) hι (fun π hπ => hd π hπ _ le_rfl)
    a₀ cf gs ha (fun ξ hξ => ⟨(hcf ξ hξ).1, (hcf ξ hξ).2.1⟩)
    (fun g hg => ⟨⟨by rw [(hgs g hg).1]; linarith, fun ξ hξ => ⟨((hgs g hg).2 ξ hξ).1, ((hgs g hg).2 ξ hξ).2.1⟩⟩, (hgs g hg).1⟩)
