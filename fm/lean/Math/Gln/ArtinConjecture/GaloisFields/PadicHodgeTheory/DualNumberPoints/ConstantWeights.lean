import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.IntegralWeights
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGalois.DualNumberFamilyDerivative
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies
def WtConst : Prop := ∀ (f : ℕ) (σ : Type) [Fintype σ] (L : Layer p f σ) (τ : ZMod f) (χ χ' : Chars p σ)
  (ν : Γ p → (Qp p)ˣ) (P : ℤ → Prop), 0 < f → IsChar L.H ν → χ ∈ L.X τ → χ' ∈ L.X τ →
  WtOver f (ν * L.μ χ) τ P → WtOver f (ν * L.μ χ') τ P
end ArtinGalois.DualNumberFamilyDerivative
namespace ArtinGalois.PadicHodgeTateDualityStatements
def WtConstC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.WtConst q _
def DualExpKernelDualOfWeightConst : Prop := WtConstC → DualExpKernelDualOfWeightFacts
end ArtinGalois.PadicHodgeTateDualityStatements
