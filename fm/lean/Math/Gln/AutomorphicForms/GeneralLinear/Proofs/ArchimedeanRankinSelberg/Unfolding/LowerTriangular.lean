import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Unfolding.SectionIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.TriangularIntegrals.RightMeasurability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingIntegrabilityBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.LeftTriangularIntegral

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ArchimedeanRankinSelberg.St_hg → LowerIwasawaMeasureFormula → PrincipalSeriesLowerTriangularValues → St_eqv → WhittakerUnfolding₂ → ZetaIntegralsUnfoldedAtZero := by
  intro _ _ hhg hlwk hflw heqv hunf 𝕜 _ _ _ μ hμ n r hr ν hν
  have := hμ.1
  have := hν.1
  have := RightTriangularIntegral.sfM μ r (n - r - 1)
  have := sc (𝕜 := 𝕜) (n := r)
  obtain ⟨cl, hcl, hmap⟩ := hlwk 𝕜 μ hμ.1 r ν hν
  obtain ⟨cu, hcu, hu⟩ := hunf 𝕜 μ hμ r ν hν
  refine ⟨((cu / cl : ℝ) : ℂ), by exact_mod_cast (div_pos hcu hcl).ne', ?_⟩
  intro X W κ hX hp hW hκc hκ f hf
  have hg := (hhg 𝕜 μ hμ.1 r).2.2.2.1
  have hc := fun A hAm hA hI => core hflw μ ν hν n cl cu hcl hmap hg X f hf (fun A κ' h => hu X A κ' hX hp h f hf) κ hκc hκ A hAm hA hI
  obtain ⟨q1, q2⟩ := heqv 𝕜 μ hμ.1 n r hr W hW.2.1
  constructor
  · intro hI
    have e : (fun p : GL (Fin r) 𝕜 × (Tri r → 𝕜) => UnfoldedZetaIntegrand hr.le W X f p * κ (∏ a, ArchimedeanRankinSelberg.du p.2 a)) = fun p => f (wl r * p.1) * W (up hr.le (ArchimedeanWhittakerIntegrals.lw p.2 * p.1)) * (∏ a : Fin r, ch (xr r X a) (ArchimedeanRankinSelberg.du p.2 a) * ((md (p.2 (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ)) * κ (∏ a, ArchimedeanRankinSelberg.du p.2 a) := by
      funext p; unfold UnfoldedZetaIntegrand; rw [map_mul]
    rw [e] at hI ⊢
    exact hc (fun h => W (up hr.le h)) (hW.1.comp (GeneralLinearForms.Proofs₂.RankinSelbergBaseFubini.cont_up 𝕜 hr.le)).measurable
      (fun y h hy => by rw [map_mul, hW.2.1 _ _ (GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable.uni_up hr.le y hy), sup_up]) hI
  · intro hI
    have hm : Measurable fun p : GL (Fin r) 𝕜 × (Fin r → Fin (n - r - 1) → 𝕜) => W (sg n ^ r * hY p.1 p.2) :=
      (hW.1.comp (continuous_const_mul _)).measurable.comp RightTriangularIntegral.hY_meas
    have e : ∀ p : GL (Fin r) 𝕜 × (Tri r → 𝕜), ∫ Y, UnfoldedIntegrandRight hr.le W X f (p, Y) * κ (∏ a, ArchimedeanRankinSelberg.du p.2 a) ∂muM μ r (n - r - 1) =
        f (wl r * p.1) * (∫ Y, W (sg n ^ r * hY (ArchimedeanWhittakerIntegrals.lw p.2 * p.1) Y) ∂muM μ r (n - r - 1)) * (∏ a : Fin r, ch (xr r X a) (ArchimedeanRankinSelberg.du p.2 a) * ((md (p.2 (dgT a)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ)) * κ (∏ a, ArchimedeanRankinSelberg.du p.2 a) := by
      intro p
      unfold UnfoldedIntegrandRight
      simp only [q1, ← mul_assoc]
      rw [integral_mul_const, integral_mul_const, integral_const_mul]
    have h1 := hI.integral_prod_left
    rw [integral_prod _ hI]
    simp only [e] at h1 ⊢
    exact hc (fun h => ∫ Y, W (sg n ^ r * hY h Y) ∂muM μ r (n - r - 1)) hm.stronglyMeasurable.integral_prod_right'.measurable
      (fun y h hy => by simpa using (q2 y h 1 hy).1) h1

end GeneralLinearForms.Proofs₂.UnfoldingIntegrabilityBound
