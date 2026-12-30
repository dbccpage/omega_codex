import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.Defs

noncomputable section
namespace FiniteCoverTheory.Converse
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] {Z : Flow}

def Thin (K : (Z → ℝ) → L.Sub Unit) (w ρ : ℝ) (X : L.Sub Unit) : Prop := ∀ ⦃φ⦄, IsOpenProfile φ → mass φ < w → w * exc X (K φ) ≤ ρ * mass φ

namespace Scene
variable [Sheaves L] [Places L] (S : Scene L Z) (w : ℕ)

structure IsThinBoundedSubbundle (θ H : ℝ) (X : L.Sub Unit) : Prop where
  isBundle₂ : Bdl X
  ht_le : ht X ≤ H
  thin : Thin (S.c.kernel w) w (rk X + θ) X

structure Spreads (θ R H : ℝ) (V : L.SubspaceFlag) : Prop where
  lawSupportedSpread : V.LawSupportedIn (Icc (-R) R)
  mean : -θ ≤ V.mean
  slim (τ) : S.IsThinBoundedSubbundle w θ H (V τ)

def Linked (θ γ R h ξ : ℝ) (V : L.SubspaceFlag) (Y : Z → L.SubspaceFlag) : Prop := ∃ F, CellIn S.InGaussianSubspaces F ∧ (∀ z, (F z).mean = 0 ∧ (F z).LawSupportedIn (Icc (-R) R)) ∧
  ∫ z in unitBand Z ξ, d2 (F z) (Y z) ≤ γ ∧
    ∀ τ, w * exc (V τ) (cellwise (S.c.kernel w) (constIndicatorProfile h (Z.pos ⁻¹' Ioo ξ (ξ + 1))) (F · (τ - θ))) ≤ θ * h

def Made (m : Z → L.SubspaceFlag) (V : L.SubspaceFlag) : Prop :=
  ∀ P, IsLat P → (∀ X : L.Sub Unit, On (⋃ w, (S.c.factor w).sites) X → P X) → (∀ ζ, (m ζ).In P) → V.In P

def Lifts (X₁ X : L.Sub Unit) : Prop := ∀ (ι : Type) (s : Finset ι) (φ : ι → Z → ℝ) (N : ι → L.Sub Unit) (N₀), (∀ i, S.InGaussianSubspaces (N i)) → S.InGaussianSubspaces N₀ →
  exc (X₁ ⊓ N₀) (glue s (fun i => S.c.kernel 1 (φ i)) N) ≤ w * exc (X ⊓ N₀) (glue s (fun i => S.c.kernel w (φ i)) N)

class Spreading : Prop where
  sup {w : ℕ} {θ θ' H H' X X'} : 0 < w → S.IsThinBoundedSubbundle w θ H X → S.IsThinBoundedSubbundle w θ' H' X' → S.IsThinBoundedSubbundle w (θ + θ') (H + H') (X ⊔ X')
  inf {w : ℕ} {θ θ' H H' X X'} : 0 < w → S.IsThinBoundedSubbundle w θ H X → S.IsThinBoundedSubbundle w θ' H' X' → S.IsThinBoundedSubbundle w (θ + θ') (H + H') (X ⊓ X')
  out {Z' : Flow} [Linear Z'] (q : Onto Z Z') (A : ℕ) : ∃ C : ℕ, ∀ᶠ j : ℕ in atTop, ∃ t₀ ∈ Icc 0 (C * log j), ∀ H o m, S.Fine q j H o m → ∀ t ≤ t₀,
    letI θ := ((j : ℝ) ^ A)⁻¹
    letI ν := j ^ C * exp (-t - o)
    ∃ w₀ > 0, ∀ w > 0, w₀ ∣ w → ∃ V, S.Spreads w θ (j ^ 8) ν V ∧ S.Made m V ∧
      (t = t₀ → ∃ V₁, S.Spreads 1 θ (j ^ 8) ν V₁ ∧ ∀ τ, S.Lifts w (V₁ τ) (V τ) ∧ rk (V τ) ≤ rk (V₁ τ) + θ) ∧
      ∀ ξ h, j ^ C * h ≤ exp (-t) → ν ≤ h * exp ξ → S.Linked w θ ((j : ℝ) ^ 3)⁻¹ (j ^ 8) h ξ V (S.T.avg m t)

end Scene
end FiniteCoverTheory.Converse
