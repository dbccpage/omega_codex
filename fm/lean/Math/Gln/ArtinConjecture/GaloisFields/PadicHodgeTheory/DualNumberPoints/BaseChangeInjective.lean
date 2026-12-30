import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.DeRhamRestriction
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
open scoped TensorProduct
namespace ArtinGalois.DualNumberFamilyDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent ArtinGalois.DeRhamExtensionStatements ArtinGalois.TriangularDeRhamStatements ArtinGalois.DualNumberDeRhamStep

def TestKillsDualCoboundariesTri : Prop :=
  ∀ (f N : ℕ) (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C] (B : Boundary p C)
    (D : Seed p f N) (A : Type) [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
    (ρ : Γ p → Matrix (Fin N) (Fin N) A) (t : Test B D ρ) (V : Submodule (Qp p) (Fin N → A)) (τ : ZMod f),
    IsRep t.L.H (ofMatrix ρ) → Stable t.L.H (ofMatrix ρ) V → ∀ (n : ℕ) (η : Fin n → Γ p → (Qp p)ˣ), Tri t.L.H (rW (ρ := ρ) V 1) η →
    ∀ χ ∈ t.L.X τ, (∀ i, ∃ g ∈ t.L.H, (η i * t.L.μ χ) g ≠ epsL g) → ∀ lam, Tangent t.L τ lam →
    ∀ (k : ℕ) (cs : Fin k → Chars p t.σ → Γ p → V) (cs' : Fin k → Γ p → V) (s s' : Fin k → Qp p)
      (v' : Fin k → A ⊗[Qp p] C),
      (∀ j, IsFamily t.L.H (t.L.π t.L.w₀) (rW (ρ := ρ) V t.L.μ₀) (cs j)) →
      (∀ j, DerFamE t.L.H lam (cs j) χ (cs' j)) →
      (∀ j, IsTestDerivativeAlong t τ (fun χ' g => (cs j χ' g : Fin N → A)) lam χ (v' j)) →
      (fun g => (∑ j, s j • cs j χ g, ∑ j, (s' j • cs j χ g + s j • cs' j g))) ∈
        B1 t.L.H (dn (rW (ρ := ρ) V 1) (t.L.μ χ) (lamHom (t.L.π t.L.w₀) lam)) →
      ∑ j, s j • t.y τ χ (fun g => (cs j χ g : Fin N → A)) = 0 ∧
        ∑ j, (s' j • t.y τ χ (fun g => (cs j χ g : Fin N → A)) + s j • v' j) = 0
end
end ArtinGalois.DualNumberFamilyDerivative
namespace ArtinGalois.PadicHodgeTateDualityStatements
def KillsDualCoboundariesTriAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.TestKillsDualCoboundariesTri q _
end ArtinGalois.PadicHodgeTateDualityStatements
