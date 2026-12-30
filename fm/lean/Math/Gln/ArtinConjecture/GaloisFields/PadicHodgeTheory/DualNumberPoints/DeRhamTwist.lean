import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.DeltaVanishing
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGalois.DualNumberFamilyDerivative
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies
def DeRhamIntegralWeightTwist : Prop :=
  ∀ (f : ℕ) (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U] [FiniteDimensional (Qp p) U]
    (ρ : Γ p → Module.End (Qp p) U) (μ : Γ p → (Qp p)ˣ) (τ : ZMod f),
    0 < f → IsExt f H → IsRep H ρ → IsChar H μ → WtOver f μ τ (fun _ => True) →
    DeRhamAt f H ρ τ → DeRhamAt f H (twist ρ μ) τ
end ArtinGalois.DualNumberFamilyDerivative
namespace ArtinGalois.PadicHodgeTateDualityStatements
def DeRhamIntegralTwistAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.DeRhamIntegralWeightTwist q _
def DualExpKernelDualOfDeRhamTwist : Prop := DeRhamIntegralTwistAllPrimes → DualExpKernelDualOfDeltaZero
end ArtinGalois.PadicHodgeTateDualityStatements
