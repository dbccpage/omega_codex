import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSlices
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedGammaFactor₂
open ArtinGalois.EllipticWhittakerLocal

def gOf (Q : (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop) (s : ℂ) : ℂ :=
  if h : ∃ P Pd ε : ℂ → ℂ, Q P Pd ε then
    h.choose_spec.choose_spec.choose s * h.choose s / h.choose_spec.choose (1 - s) else 0

theorem rankinSelbergGamma_eq_gOf {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (s : ℂ) :
    rankinSelbergGamma D σ τ s = gOf (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε) s := rfl

theorem rankinSelbergGamma_congr {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ σ' : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m)
    (e : ∀ P Pd ε : ℂ → ℂ, LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε ↔ LocalCorrespondence.HasLocalLAndEpsilonFactors D σ' τ P Pd ε) (s : ℂ) :
    rankinSelbergGamma D σ τ s = rankinSelbergGamma D σ' τ s := by
  rw [rankinSelbergGamma_eq_gOf, rankinSelbergGamma_eq_gOf]
  have : (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε) =
      (fun P Pd ε => LocalCorrespondence.HasLocalLAndEpsilonFactors D σ' τ P Pd ε ∧ IsNormalizedLocalFactors x P Pd ε) := by
    funext P Pd ε; rw [e]
  rw [this]

theorem le_true_of_lt {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (h : n < m)
    (P Pd ε : ℂ → ℂ) : LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ P Pd ε := by
  intro ω _
  refine ⟨fun h' => absurd h' (by omega), fun k h1 h2 => absurd (h1.trans h2.symm) (by omega)⟩

theorem rankinSelbergGamma_eq_of_lt {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (σ σ' : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m) (h : n < m)
    (s : ℂ) : rankinSelbergGamma D σ τ s = rankinSelbergGamma D σ' τ s :=
  rankinSelbergGamma_congr D σ σ' τ (fun P Pd ε =>
    ⟨fun _ => le_true_of_lt D σ' τ h P Pd ε, fun _ => le_true_of_lt D σ τ h P Pd ε⟩) s

end ArtinGaloisProofs.UnramifiedGammaFactor₂
