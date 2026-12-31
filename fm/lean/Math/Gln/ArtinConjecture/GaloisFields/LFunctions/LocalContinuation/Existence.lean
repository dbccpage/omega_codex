import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalContinuation.Nonvanishing
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

section assemble
variable {B : Base} (W : TowerWithFamilies B) (ϑ : ℝ) (v : B.V) {m : ℕ} (π : Fin m → B.Form) (M : ℝ)

theorem continuous_Gf {ι : Type} [Fintype ι] (cF : (Fin m → ℝ) → ι → ℂ) (κ : ι → ℂ) (σ : ι → Bool) (u : ℂ)
    (hc : ∀ k, Continuous fun t => cF t k) (hD : ∀ t, DenominatorFactorProduct (cF t) κ σ u ≠ 0) :
    Continuous fun t => SignedFactorProduct (cF t) κ σ u := by
  simp only [eq_numeratorFactorProduct_mul_inv_denominator]
  have hN : Continuous fun t => NumeratorFactorProduct (cF t) κ σ u := by
    unfold NumeratorFactorProduct
    refine continuous_finset_prod _ fun k _ => ?_
    by_cases h : σ k
    · simp only [h, if_true, wf]; exact continuous_const.sub ((hc k).mul continuous_const)
    · simp only [h]; exact continuous_const
  have hD' : Continuous fun t => DenominatorFactorProduct (cF t) κ σ u := by
    unfold DenominatorFactorProduct
    refine continuous_finset_prod _ fun k _ => ?_
    by_cases h : σ k
    · simp only [h]; exact continuous_const
    · simp only [h, wf]; exact continuous_const.sub ((hc k).mul continuous_const)
  exact hN.mul (hD'.inv₀ hD)

theorem assemble (hϑ : 0 < ϑ) (hM : -ϑ / 8 < M) {ι : Type} [Fintype ι] (cF : (Fin m → ℝ) → ι → ℂ)
    (κ : ι → ℂ) (σ : ι → Bool)
    (hrep : ∀ t u, |u.re| < ϑ / 8 → LocalExponentialFactor v (DualShiftDifference W π t u) = SignedFactorProduct (cF t) κ σ u)
    (hκ : ∀ k, σ k = false → κ k ≠ 0)
    (hD : ∀ t (u : ℂ), |u.re| < ϑ / 8 → DenominatorFactorProduct (cF t) κ σ u ≠ 0)
    (hM0 : ∀ t, NumeratorFactorProduct (cF t) κ σ M ≠ 0 ∧ DenominatorFactorProduct (cF t) κ σ M ≠ 0)
    (hc : ∀ k, Continuous fun t => cF t k) :
    (∀ t, (∃ U G, IsStripContinuation W ϑ v π t M U G) ∧ AvC W ϑ v π t M ≠ 0) ∧ Continuous fun t => AvC W ϑ v π t M := by
  have key1 : ∀ t, ∃ U G, IsStripContinuation W ϑ v π t M U G := by
    intro t
    obtain ⟨U, h1, h2, h3, h4, h5, h6⟩ := exist_U (cF t) κ σ ϑ M hM hκ (hD t) (hM0 t).2
    exact ⟨U, SignedFactorProduct (cF t) κ σ, h1, h2, h3, h4, h5, h6, fun u hu => (hrep t u hu).symm⟩
  have key2 : ∀ t, AvC W ϑ v π t M = SignedFactorProduct (cF t) κ σ M := by
    intro t
    unfold AvC
    rw [dif_pos (key1 t)]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (key1 t).choose_spec.choose_spec
    exact uniq_M (cF t) κ σ ϑ M hϑ _ _ h1 h2 h3 h5 h6 (fun u hu => (h7 u hu).trans (hrep t u hu)) (hD t) (hM0 t).2
  refine ⟨fun t => ⟨key1 t, ?_⟩, ?_⟩
  · rw [key2, eq_numeratorFactorProduct_mul_inv_denominator]
    exact mul_ne_zero (hM0 t).1 (inv_ne_zero (hM0 t).2)
  · simp only [key2]
    exact continuous_Gf cF κ σ M hc fun t => (hM0 t).2
end assemble

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
