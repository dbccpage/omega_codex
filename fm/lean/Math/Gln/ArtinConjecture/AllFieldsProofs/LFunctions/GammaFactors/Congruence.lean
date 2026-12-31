import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.CongruenceStatement
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsLemmas.GammaFactorCongruence

theorem zeta_congr {K : Type} [Field K] [NumberField K] (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (φ c c' : w.adicCompletion K → ℂ)
    (h : ∀ x, x ≠ 0 → c x = c' x) (s : ℂ) : ArtinAllFieldsProofs.Z.zeta w φ c s = ArtinAllFieldsProofs.Z.zeta w φ c' s := by
  unfold ArtinAllFieldsProofs.Z.zeta
  refine tsum_congr fun n => ?_
  congr 2
  refine Set.indicator_congr fun x hx => ?_
  have hx0 : x ≠ 0 := by
    intro e
    subst e
    simp [ArtinAllFieldsProofs.Z.shell] at hx
  show φ x * c x = φ x * c' x
  rw [h x hx0]

theorem isGamma_congr {K : Type} [Field K] [NumberField K] (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (c c' : w.adicCompletion K → ℂ)
    (h : ∀ x, x ≠ 0 → c x = c' x) : ArtinAllFieldsProofs.Z.IsGamma w c = ArtinAllFieldsProofs.Z.IsGamma w c' := by
  funext R
  have hi : ∀ x, x ≠ 0 → (c x)⁻¹ = (c' x)⁻¹ := fun x hx => by rw [h x hx]
  unfold ArtinAllFieldsProofs.Z.IsGamma
  simp only [fun φ s => zeta_congr w φ c c' h s, fun φ s => zeta_congr w φ (fun x => (c x)⁻¹) (fun x => (c' x)⁻¹) hi s]

end ArtinAllFieldsLemmas.GammaFactorCongruence

theorem ArtinAllFieldsProofs.Z.G.gammaCongr_holds : ArtinAllFieldsProofs.Z.G.GammaCongr := by
  unfold ArtinAllFieldsProofs.Z.G.GammaCongr
  intro K _ _ w c c' h s
  unfold ArtinAllFieldsProofs.Z.gamma
  rw [ArtinAllFieldsLemmas.GammaFactorCongruence.isGamma_congr w c c' h]

end
