import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.DeRhamTwist
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGalois.DualNumberFamilyDerivative
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies
def WtX : Prop := ∀ (f N : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (D : Seed p f N) (τ : ZMod f) (χ : Chars p σ),
  0 < f → D.Fits L → χ ∈ L.X τ → WtOver f (L.μ χ) τ (fun _ => True)
def GenEps : Prop := ∀ (H : Subgroup (Γ p)) (ν : Γ p → (Qp p)ˣ), IsOpen (H : Set (Γ p)) → IsChar H ν →
  Generic H (ofChar ν) → ∃ g ∈ H, ν g ≠ epsL g
end ArtinGalois.DualNumberFamilyDerivative
namespace ArtinGalois.PadicHodgeTateDualityStatements
def CharacterWeightAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.WtX q _
def GenEpsC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.GenEps q _
def DualExpKernelDualOfWeightFacts : Prop := CharacterWeightAllPrimes → GenEpsC → DualExpKernelDualOfDeRhamTwist
end ArtinGalois.PadicHodgeTateDualityStatements
