import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Derivatives
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.DualNumberFamilyDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements ArtinGalois.TriangularDeRhamStatements ArtinGalois.DualNumberDeRhamStep

def DeltaZero : Prop := @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality p _ → @ArtinGalois.TateSenFontaineInputs.TateSenSemilinearTwist p _ → @ArtinGalois.TateSenFontaineInputs.TateWeightUnique p _ → @TriangularDeRhamBaseHypotheses p _ →
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C] (B : Boundary p C)
    (D : Seed p f N) (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (W : Submodule (Qp p) (Fin N → A))
    (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ) (τ : ZMod f) (r : ℝ) (M : ℕ)
    (q : Chars p t.σ → (Γ p → W) →ₗ[Qp p] Fin M → Qp p),
    7 ≤ p → 3 ≤ f → IsRep D.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) W → Std t W →
    Tri t.L.H (rW (ρ := ρ) W 1) η → DeRhamAt f t.L.H (rW (ρ := ρ) W 1) τ → 0 < r → r < 1 →
    (∀ χ ∈ t.L.X τ, ∀ i, WtOver f (η i * t.L.μ χ) τ (· ≤ 0)) →
    (∀ χ ∈ t.L.X τ ∩ ball r, ∀ c ∈ Z1 t.L.H (rW (ρ := ρ) W (t.L.μ χ)),
      (q χ c = 0 ↔ KerExpStar t.L.H (rW (ρ := ρ) W (t.L.μ χ)) (idem p f τ) c)) →
    ∀ (c : Fin (t.L.H.index / f * Module.finrank (Qp p) W + 1) → Chars p t.σ → Γ p → W)
      (I : Fin (t.L.H.index / f * Module.finrank (Qp p) W) → Fin M),
      (∀ i, IsFamily t.L.H (t.L.π t.L.w₀) (rW (ρ := ρ) W t.L.μ₀) (c i)) →
      ∀ χ' ∈ t.L.X τ ∩ ball r,
        ∑ i : Fin (t.L.H.index / f * Module.finrank (Qp p) W + 1), ((-1 : Qp p) ^ (i : ℕ)) • (t.y τ χ' (fun g => (c i χ' g : Fin N → A)) *
          algebraMap (Qp p) (A ⊗[Qp p] C) (Matrix.det fun a b => q χ' (c (i.succAbove b) χ') (I a))) = 0
end
end ArtinGalois.DualNumberFamilyDerivative
namespace ArtinGalois.PadicHodgeTateDualityStatements
def DeltaZeroC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.DeltaZero q _
def DualExpKernelDualOfDeltaZero : Prop := DeltaZeroC → DualExpKernelDualAllPrimes
end ArtinGalois.PadicHodgeTateDualityStatements
