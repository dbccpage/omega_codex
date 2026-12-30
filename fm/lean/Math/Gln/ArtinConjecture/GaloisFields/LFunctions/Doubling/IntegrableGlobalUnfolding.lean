import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SmoothGlobalUnfolding
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TDblG3
open Matrix MeasureTheory ArtinGalois.UnitaryWeilRepresentation ArtinGalois.TEis ArtinGalois.TEisG ArtinGalois.TEisA ArtinGalois.UGrp
open scoped Classical

variable {Kp : Type} [Field Kp] [NumberField Kp] {N : ℕ}

def blk {R : Type} [CommRing R] (g₁ g₂ : GL (Fin N) R) : GL (Fin N ⊕ Fin N) R :=
  ⟨fromBlocks g₁.1 0 0 g₂.1, fromBlocks (g₁⁻¹).1 0 0 (g₂⁻¹).1, by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩

def iota (D : Datum Kp (Fin N)) (M : GL (Fin N ⊕ Fin N) (QuadraticExtensionField D.d)) (g₁ g₂ : GL (Fin N) (QuadraticAdeleRing D.d)) :
    GL (Fin N ⊕ Fin N) (QuadraticAdeleRing D.d) :=
  rationalToAdelicGL₈ D.d N M * blk g₁ g₂ * (rationalToAdelicGL₈ D.d N M)⁻¹

def GanQiuTakedaUnfoldingTermwise : Prop := ∀ (Kp : Type) [Field Kp] [NumberField Kp] (N : ℕ) (D : Datum Kp (Fin N))
  (χ : (QuadraticAdeleRing D.d)ˣ →* ℂˣ) (F : HolFam D.d N χ) (σ : Submodule ℂ ((ArtinGalois.UGrpF.ud D).H → ℂ))
  (μ : Measure (ArtinGalois.UGrpF.ud D).H) (Fd : Set (ArtinGalois.UGrpF.ud D).H) (M : GL (Fin N ⊕ Fin N) (QuadraticExtensionField D.d))
  (δ : DoubledUnitaryGroup (cK D.d) N) (ω : QuadraticExtensionField D.d) (φ₁ φ₂ : (ArtinGalois.UGrpF.ud D).H → ℂ),
  0 < N → IsAutChar D.d χ → μ.IsHaarMeasure → IsFundamentalDomain (ArtinGalois.UGrpF.ud D).Γ Fd μ →
  SymplecticTransfer.CuspRep (ArtinGalois.UGrpF.ud D).Γ (ArtinGalois.UGrpF.ud D).𝒩 μ Fd σ → φ₁ ∈ σ → φ₂ ∈ σ →
  ω ≠ 0 → star ω = -ω → dag (cK D.d) M.1 * J N * M.1 = ω • fromBlocks D.H 0 0 (-D.H) →
  (∀ (w : Fin N → QuadraticExtensionField D.d) (i : Fin N), ((δ.1.1 * M.1) *ᵥ Sum.elim w w) (Sum.inr i) = 0) →
  ∃ c : ℝ, ∀ s : ℂ, c < s.re →
    Integrable (fun p : (ArtinGalois.UGrpF.ud D).H × (ArtinGalois.UGrpF.ud D).H =>
      ((∑' x : Cosets D.d N, ‖F.f s (rationalToAdelicGL₈ D.d N (Quotient.out x).1 * iota D M p.1.1 p.2.1)‖ : ℝ) : ℂ) *
        ‖φ₁ p.1‖ * ‖φ₂ p.2‖) ((μ.restrict Fd).prod (μ.restrict Fd)) →
    (∫ g₁ in Fd, ∫ g₂ in Fd, Eis D.d N (F.f s) (iota D M g₁.1 g₂.1) * φ₁ g₁ * star (φ₂ g₂) ∂μ ∂μ) =
      ∫ g, F.f s (rationalToAdelicGL₈ D.d N δ.1 * iota D M g.1 1) *
        (∫ h in Fd, (χ (GeneralLinearGroup.det h.1) : ℂ) * φ₁ (h * g) * star (φ₂ h) ∂μ) ∂μ

end ArtinGalois.TDblG3
