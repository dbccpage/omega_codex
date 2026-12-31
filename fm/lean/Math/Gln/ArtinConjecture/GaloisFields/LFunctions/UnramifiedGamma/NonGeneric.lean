import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part02
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedFamilies.GammaMeasurable
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NongenericGammaFactor
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem inv_cont (D : LocalCorrespondence.Ms x) : Continuous (D.ψ⁻¹ : AddChar x.K Circle) := by
  have : ⇑(D.ψ⁻¹ : AddChar x.K Circle) = fun y => D.ψ (-y) := funext fun y => AddChar.inv_apply _ _
  rw [this]
  exact D.cont.comp continuous_neg

theorem whittaker_eq_zero_of_not_generic (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x m) (hg : ¬ σ.Generic) : ∀ W ∈ σ.Wh D.ψ⁻¹, W = 0 := by
  intro W hW
  by_contra hne
  exact hg ((LocalCorrespondence.LocalGenericityComparison.gen σ D.ψ⁻¹ (inv_cont D) fun h => D.ne (inv_eq_one.1 h)).2
    ⟨W, LocalCorrespondence.GenericIrreducibleCharacters.wh σ D.ψ⁻¹ ▸ hW, hne⟩)

theorem not_functionalEquation_of_fst_eq_zero {P Pd ε : ℂ → ℂ} {I : Set ((ℂ → ℂ) × (ℂ → ℂ))} (hI : ∀ Ψ ∈ I, Ψ.1 = 0) : ¬ HasLocalFactors x I P Pd ε := by
  rintro ⟨⟨Ψ, hΨ, -, c, hc⟩, -, -⟩
  have h0 : Ψ = 0 := by
    have hsub : Submodule.span ℂ (Prod.fst '' I) ≤ ⊥ :=
      Submodule.span_le.2 (by rintro _ ⟨p, hp, rfl⟩; simp [hI p hp])
    simpa using hsub hΨ
  have := hc ((c + 1 : ℝ) : ℂ) (by simp)
  simp [h0] at this

theorem intN_eq_zero_of_forall_eq_zero (D : LocalCorrespondence.Ms x) {f : x.G m → ℂ} (hf : ∀ g, f g = 0) : LocalCorrespondence.iwasawaIntegral₂ D f = 0 := by
  obtain rfl : f = fun _ => 0 := funext hf
  simp [LocalCorrespondence.iwasawaIntegral₂, LocalCorrespondence.ev]

theorem le_mono (D : LocalCorrespondence.Ms x) (τ τ' : LocalCorrespondence.Irr x n) (σ : LocalCorrespondence.Irr x m) (hg : ¬ σ.Generic) {P Pd ε : ℂ → ℂ}
    (h : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ P Pd ε) : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ' σ P Pd ε := by
  intro ω hω
  have hz := whittaker_eq_zero_of_not_generic D σ hg
  obtain ⟨h1, h2⟩ := h ω hω
  refine ⟨fun hmn => (not_functionalEquation_of_fst_eq_zero ?_ (h1 hmn)).elim, fun k hn hm => (not_functionalEquation_of_fst_eq_zero ?_ (h2 k hn hm)).elim⟩
  · rintro _ ⟨W, -, W', hW', rfl⟩
    funext s
    exact intN_eq_zero_of_forall_eq_zero D fun g => by simp [hz W' hW']
  · subst hn hm
    rintro _ ⟨W, -, W', hW', φ, -, -, rfl⟩
    funext s
    exact intN_eq_zero_of_forall_eq_zero D fun g => by simp [hz W' hW']

theorem gam (D : LocalCorrespondence.Ms x) (τ τ' : LocalCorrespondence.Irr x n) (σ : LocalCorrespondence.Irr x m) (hg : ¬ σ.Generic) (s : ℂ) :
    ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ σ s = ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma D τ' σ s := by
  have e : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ = LocalCorrespondence.HasLocalLAndEpsilonFactors D τ' σ := by
    funext P Pd ε
    exact propext ⟨le_mono D τ τ' σ hg, le_mono D τ' τ σ hg⟩
  unfold ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma
  exact congrArg (fun L : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop =>
    if h : ∃ P Pd ε : ℂ → ℂ, L P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x P Pd ε then
      h.choose_spec.choose_spec.choose s * h.choose s / h.choose_spec.choose (1 - s) else (0 : ℂ)) e

end ArtinGaloisProofs.NongenericGammaFactor

theorem ArtinGalois.AutomorphicHeckeAnalysis.GammaFactorMeasurability.gammaIndependentOfNotGeneric_holds : ArtinGalois.AutomorphicHeckeAnalysis.GammaFactorMeasurability.GammaIndependentOfNotGeneric := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.GammaFactorMeasurability.GammaIndependentOfNotGeneric
  intro x D n m τ τ' σ hg s
  exact ArtinGaloisProofs.NongenericGammaFactor.gam D τ τ' σ hg s
