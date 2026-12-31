import Gln.ArtinConjecture.GaloisFields.PadicGroups.Contragredient.IsomorphismInvariance
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.RieszHypotheses
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitRieszRepresentative
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem kirillovPairing_mul_eq_haarIntegral {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
    (Q : QS G) {m : ℕ} (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) {σ₁ σ₂ τ₁ τ₂ : LocalCorrespondence.Irr Q.x (m + 1)}
    (h1 : σ₁.Iso τ₁) (h2 : σ₂.Iso τ₂) {Wb₁ Wb₂ : Q.x.G (m + 1) → ℂ}
    (hw : Wb₁ ∈ τ₁.Wh Q.D.ψ ∧ Wb₂ ∈ τ₂.Wh Q.D.ψ⁻¹ ∧ ∀ W₁ ∈ τ₁.Wh Q.D.ψ, ∀ W₂ ∈ τ₂.Wh Q.D.ψ⁻¹,
      kirD Q.D Wb₁ W₁ * kirD Q.D Wb₂ W₂ = Q.haarIntegralModCenter fun s => Φ s * conj (Q.SplitTestFunctionOfWhittaker W₁ W₂ s)) :
    Wb₁ ∈ σ₁.Wh Q.D.ψ ∧ Wb₂ ∈ σ₂.Wh Q.D.ψ⁻¹ ∧ ∀ W₁ ∈ σ₁.Wh Q.D.ψ, ∀ W₂ ∈ σ₂.Wh Q.D.ψ⁻¹,
      kirD Q.D Wb₁ W₁ * kirD Q.D Wb₂ W₂ = Q.haarIntegralModCenter fun s => Φ s * conj (Q.SplitTestFunctionOfWhittaker W₁ W₂ s) := by
  rw [whittakerModel_eq_of_iso₅ h1, whittakerModel_eq_of_iso₅ h2]
  exact hw

theorem stdD_DsW {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {κ : ℕ} {O : ℝ} (S : Sys T Tw n gc g κ O) (hY : ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S) (i : ArtinGalois.PW.Fam Tw) :
    ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 (ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0) := by
  obtain ⟨-, x, hx⟩ := hY
  have hex : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L12.EOk S x := ⟨x, hx⟩
  have hE : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L10.IsStandardSystemDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L12.T0 S) i 0 D := by
    have hx' := Classical.choose_spec hex
    obtain ⟨D, hD, -⟩ := hx'.2.2.2.2.2.2 i 0 (by intro p hp; simp at hp)
    refine ⟨D, ?_⟩
    unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 ArtinGalois.AutomorphicHeckeAnalysis.L12.T0
    rw [dif_pos hex, dif_pos hex]
    exact hD
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW
  rw [dif_pos hE]
  exact Classical.choose_spec hE

end ArtinGaloisProofs.SplitRieszRepresentative
