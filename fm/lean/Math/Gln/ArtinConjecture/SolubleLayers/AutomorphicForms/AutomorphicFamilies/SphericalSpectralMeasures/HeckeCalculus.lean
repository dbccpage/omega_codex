import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.SphericalSpectralMeasures.JointSpectrum
noncomputable section
namespace ArtinSoluble.X.Fr.SphericalSpectralMeasure
open NumberField MeasureTheory Filter ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Model.calculus (M : Model Z Sg H) (hS : SpecThm) (hr : 0 < r) : ∃ C : Calc (Dat k) H,
    (∀ w, ∀ᵐ x ∂C.μ w, x ∈ Box Sg r) ∧
    (∀ v ∉ Sg, ∀ y, C.Φ ((Box Sg r).indicator fun x => evX x v y⁻¹) = M.T v y) ∧
    (∀ A : H →L[ℂ] H, (∀ v ∉ Sg, ∀ y, Commute A (M.T v y)) → ∀ G, IsBoundedMeasurable₃ G → Commute A (C.Φ G)) ∧
    ∀ (w w' : V Z Sg) ν d G, Z.IsMixedSpectralMeasure Sg w.1 w'.1 ν d → IsBoundedMeasurable₃ G →
      ∫ x, G x * d x ∂ν = inner ℂ (M.ι w') (C.Φ G (M.ι w)) := by
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨C, hB, hC, com⟩ := M.calculus' hS
  refine ⟨C, hB, hC, com, fun w w' ν d G h hG => ?_⟩
  obtain ⟨ν', d', h', -, e⟩ := M.exists_mixedSpectralMeasure hC hB w w'
  exact (isMixedSpectralMeasure_uniq h h' hG).trans (e G hG)

end ArtinSoluble.X.Fr.SphericalSpectralMeasure
