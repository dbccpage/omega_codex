import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergIntegrals.Smoothing
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

def boxSmoothing {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n m : ℕ) (l : Fin (n - m - 1) → ℕ) (V : x.G n → ℂ) : x.G n → ℂ := fun g =>
  ∫ u in {u : Fin (n - m - 1) × Fin m → x.K | ∀ p, ‖u p‖ ≤ (x.q : ℝ) ^ l p.1},
    LocalCorrespondence.ev V (g.val * LocalCorrespondence.blk n (1 : x.G m) u) ∂Measure.pi fun _ => D.dx
def BoxSmoothingZetaIdentity : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n m : ℕ) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m), 0 < m → m < n →
  σ.Generic → τ.Generic → ∀ V ∈ σ.Wh D.ψ, ∀ W' ∈ τ.Wh D.ψ⁻¹, ∃ (l₀ : ℕ) (c : ℝ), ∀ l : Fin (n - m - 1) → ℕ,
    (∀ i, l₀ ≤ l i) → boxSmoothing D n m l V ∈ σ.Wh D.ψ ∧ ∀ s : ℂ, c < s.re →
      LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 (boxSmoothing D n m l V) W' s = LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - m - 1) V W' s
def BoxSmoothingDualZetaIdentity : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n m : ℕ) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m), 0 < m → m < n →
  σ.Generic → τ.Generic → ∀ V ∈ σ.Wh D.ψ, ∀ W' ∈ τ.Wh D.ψ⁻¹, ∃ c : ℝ, ∀ l₀ : ℕ, ∃ l : Fin (n - m - 1) → ℕ,
    (∀ i, l₀ ≤ l i) ∧ ∀ s : ℂ, c < s.re →
      LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - m - 1) (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde (boxSmoothing D n m l V))) (LocalCorrespondence.tilde W') s =
        LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V)) (LocalCorrespondence.tilde W') s
def BoxSmoothingZetaIdentityClaim : Prop := BoxSmoothingZetaIdentity
def BoxSmoothingDualOfWhittakerStep : Prop := WhittakerOrbitalStep → BoxSmoothingDualZetaIdentity
def JShift3 : Prop := BoxSmoothingZetaIdentity → BoxSmoothingDualZetaIdentity → JShiftSt
end ArtinGalois.EllipticWhittakerLocal
