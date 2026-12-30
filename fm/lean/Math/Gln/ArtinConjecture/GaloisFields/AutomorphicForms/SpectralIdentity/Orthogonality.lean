import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.VanishingComponents
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestSpectralIdentity
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt

theorem integ_cusp {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} (φ ψ : RamanujanSelberg.G k N → ℂ)
    (hv : (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤) (h1 : RamanujanSelberg.IsCuspForm φ) (h2 : RamanujanSelberg.IsCuspForm ψ) :
    IntegrableOn (fun x => φ x * conj (ψ x)) ((g.Z N).D ∩ determinantSlab₂) (g.Z N).μ := by
  have : IsFiniteMeasure ((g.Z N).μ.restrict ((g.Z N).D ∩ determinantSlab₂)) := isFiniteMeasure_restrict.2 (ne_of_lt hv)
  obtain ⟨C₁, hC₁⟩ := h1.bdd
  obtain ⟨C₂, hC₂⟩ := h2.bdd
  have hc : Continuous fun x => φ x * conj (ψ x) := h1.cont.mul (Complex.continuous_conj.comp h2.cont)
  refine Integrable.of_bound hc.aestronglyMeasurable (C₁ * C₂) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_conj]
  exact mul_le_mul (hC₁ x) (hC₂ x) (norm_nonneg _) (le_trans (norm_nonneg _) (hC₁ x))

theorem orth (hF : FinVol) (hH : HeckeOrth) : Orth := by
  intro H k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hTw S i ψ hψ hθ τ φ hφ
  have : Fintype (ArtinGalois.PW.Mem Tw i) := Fintype.ofFinite _
  have hv := hF H k g (2 * n + 1)
  have hint : ∀ τ', IntegrableOn (fun x => ψ τ' x * conj (φ x)) ((g.Z (2 * n + 1)).D ∩ determinantSlab₂) (g.Z (2 * n + 1)).μ := by
    intro τ'
    rcases hψ τ' with h0 | hI
    · simp only [h0, Pi.zero_apply, zero_mul]
      exact integrableOn_zero
    · exact integ_cusp g _ _ hv hI.1 hφ.1
  have hzero : ∀ τ', τ' ≠ τ → peterssonProduct g (ψ τ') φ = 0 := by
    intro τ' hne
    rcases hψ τ' with h0 | hI
    · simp only [peterssonProduct, h0, Pi.zero_apply, zero_mul, integral_zero]
    · exact hH H k k' L K hS T gc hB g n O hn Tw hTw i τ τ' (ψ τ') φ hne hI hφ
  have hsum : peterssonProduct g (g.θ (S.Φ i 0)) φ = ∑ τ' : ArtinGalois.PW.Mem Tw i, peterssonProduct g (ψ τ') φ := by
    unfold peterssonProduct
    have e : (fun x => g.θ (S.Φ i 0) x * conj (φ x)) = fun x => ∑ τ' : ArtinGalois.PW.Mem Tw i, ψ τ' x * conj (φ x) := by
      funext x
      rw [hθ x, finsum_eq_sum_of_fintype, Finset.sum_mul]
    rw [e, integral_finsetSum _ (fun τ' _ => hint τ')]
  rw [hsum, Finset.sum_eq_single τ (fun τ' _ hne => hzero τ' hne) (fun h => absurd (Finset.mem_univ τ) h)]
end ArtinGaloisProofs.MeanTestSpectralIdentity
