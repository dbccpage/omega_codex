import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergIntegrals.FunctionalEquation
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

def smoothV {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (n m R : ℕ) (V : x.G n → ℂ) : x.G n → ℂ := fun g =>
  ∫ u in {u : Fin (n - m - 1) × Fin m → x.K | ∀ p, ‖u p‖ ≤ (x.q : ℝ) ^ R},
    LocalCorrespondence.ev V (g.val * LocalCorrespondence.blk n (1 : x.G m) u) ∂Measure.pi fun _ => D.dx
def SmoothingZetaIdentity : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n m : ℕ) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m), 0 < m → m < n →
  σ.Generic → τ.Generic → ∀ V ∈ σ.Wh D.ψ, ∀ W' ∈ τ.Wh D.ψ⁻¹, ∃ (R₀ : ℕ) (c : ℝ), ∀ R, R₀ ≤ R →
    smoothV D n m R V ∈ σ.Wh D.ψ ∧ ∀ s : ℂ, c < s.re →
      LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 (smoothV D n m R V) W' s = LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - m - 1) V W' s
def SmoothingDualZetaIdentity : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n m : ℕ) (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr x m), 0 < m → m < n →
  σ.Generic → τ.Generic → ∀ V ∈ σ.Wh D.ψ, ∀ W' ∈ τ.Wh D.ψ⁻¹, ∃ (R₀ : ℕ) (c : ℝ), ∀ R, R₀ ≤ R → ∀ s : ℂ, c < s.re →
    LocalCorrespondence.RankinSelbergIntegralLowerRank D (n - m - 1) (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde (smoothV D n m R V))) (LocalCorrespondence.tilde W') s =
      LocalCorrespondence.RankinSelbergIntegralLowerRank D 0 (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V)) (LocalCorrespondence.tilde W') s
def SmoothingZetaStatement : Prop := SmoothingZetaIdentity
def SmoothingDualZetaOfOrbitalStep : Prop := WhittakerOrbitalStep → SmoothingDualZetaIdentity
def JShift2 : Prop := SmoothingZetaIdentity → SmoothingDualZetaIdentity → JShiftSt
end ArtinGalois.EllipticWhittakerLocal
