import Gln.AutomorphicForms.GeneralLinear.SphericalVectors.ArchimedeanLocal
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FunctionalEquation.WhittakerFunctions

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanAveragedIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.SphericalVectors

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem ii0 (hlst : JacquetFunctionals.ExponentListShiftRules) (L : List CharacterEntry) : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (auxiliaryItem₄ L (0 : Fin n → ℂ)) = NormalisedPrincipalSeries L := by
  obtain ⟨-, h2, -, -, -, -, h7⟩ := hlst n L 0 0 0 0
  refine h7 𝕜 _ fun i hi => ?_
  have := h2 ⟨i, hi⟩
  simpa using this

theorem ctk [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hlam : ArchimedeanWhittaker.St_lam) (hlst : JacquetFunctionals.ExponentListShiftRules) (μ : Measure 𝕜) (c : 𝕜) (L : List CharacterEntry) (hμ : IsSelfDualMeasure μ) (hc : c ≠ 0) :
    Ctk (NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L) (lam μ c L) := by
  have hl := hlam 𝕜 μ n c hμ hc
  obtain ⟨N, C, h⟩ := hl.cts L 0
  refine ⟨N, C, fun f' hf' B hB => ?_⟩
  have := h 0 (by simp) f' (by rw [ii0 hlst L]; exact hf') B hB
  rwa [← hl.nrm L] at this

theorem intg (hk2 : JacquetFunctionals.St_k2) (hbK : CompactWeightProperties) (ν : Measure (GL (Fin n) 𝕜)) (hν : NuK ν) (g : GL (Fin n) 𝕜) (r : ℕ) :
    Integrable (fun o : GL (Fin n) 𝕜 => bK o * ((sz (g * o) : ℝ) : ℂ) ^ r) ν := by
  have := hν.1
  have hc : Continuous (fun o : GL (Fin n) 𝕜 => bK o * ((sz (g * o) : ℝ) : ℂ) ^ r) :=
    (hbK 𝕜 n ν hν).1.mul ((Complex.continuous_ofReal.comp (GeneralLinearForms.Proofs₂.WhittakerWeakFunctionalEquation.continuous_matrixSize₄.comp (continuous_const.mul continuous_id))).pow r)
  obtain ⟨C, hC⟩ := (hk2 𝕜 n).1.exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.of_bound hc.aestronglyMeasurable C (hν.2.1.mono fun o ho => hC o ho)

theorem main : ArchimedeanWhittaker.St_lam → JacquetFunctionals.ExponentListShiftRules → JacquetFunctionals.St_k2 → ArchimedeanRankinSelberg.St_lint → CompactWeightProperties → WeightedMeanInInducedSpace := by
  intro hlam hlst hk2 hlint hbK 𝕜 _ _ _ μ n c L ν hμ hc hν f hf
  have hCt := ctk (n := n) hlam hlst μ c L hμ hc
  have H := fun g : GL (Fin n) 𝕜 => hlint 𝕜 n L (lam μ c L) hCt (GL (Fin n) 𝕜) ν (fun o => g * o) bK
    (continuous_const.mul continuous_id).measurable (hbK 𝕜 n ν hν).1.aestronglyMeasurable (intg hk2 hbK ν hν g) f hf
  refine ⟨?_, ?_, ?_⟩
  · have := (H 1).1
    simp only [one_mul] at this
    exact this
  · intro κ hκ hd g
    simp only [mK, MonoidHom.id_apply]
    have e := (Homeomorph.mulLeft κ).measurableEmbedding.integral_map (μ := ν) (fun o => bK o * f (g * o))
    have e2 : ν.map (Homeomorph.mulLeft κ) = ν := (hν.2.2 κ hκ).1
    rw [e2] at e
    rw [e]
    refine integral_congr_ae (Eventually.of_forall fun o => ?_)
    simp only [Homeomorph.coe_mulLeft]
    rw [((hbK 𝕜 n ν hν).2.2.1 κ o hκ hd).1, mul_assoc]
  · intro g
    have := (H g).2
    simp only [Wf, mK, MonoidHom.id_apply]
    simpa [mul_assoc] using this

end GeneralLinearForms.Proofs₂.ArchimedeanAveragedIntegral
