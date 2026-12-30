import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.BaseChangeInjective
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter
namespace ArtinGalois.DualNumberFamilyDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open ArtinGalois.DeRhamFamilies ArtinGalois.DualNumberPointsTangent

def ExpInjS : Prop := ∀ (f : ℕ) (H : Subgroup (Γ p)) (U : Type) [AddCommGroup U] [Module (Qp p) U]
  [FiniteDimensional (Qp p) U] (ρ : Γ p → Module.End (Qp p) U) (V : Submodule (Qp p) U) (n : ℕ)
  (η : Fin n → Γ p → (Qp p)ˣ) (μ : Γ p → (Qp p)ˣ) (l : Γ p → Qp p) (τ : ZMod f), 0 < f → IsExt f H → IsRep H ρ →
  IsChar H μ → IsHom H l → Stable H ρ V → Tri H ρ η → (∀ i, Generic H (ofChar (η i * μ))) → DeRhamAt f H ρ τ →
  (∀ i, WtOver f (η i * μ) τ (· ≤ 0)) → (∀ s, Over f s τ → HasWt l s 0) →
  ∀ b ∈ Z1 H (dn (restr V ρ) μ l),
    KerExpStar H (dn ρ μ l) (idem p f τ) (fun g => (((b g).1 : U), ((b g).2 : U))) →
      KerExpStar H (dn (restr V ρ) μ l) (idem p f τ) b

def HomDualExpKernelCriterion : Prop := ∀ (f : ℕ) (H : Subgroup (Γ p)) (l : Γ p → Qp p) (τ : ZMod f), 0 < f → IsExt f H → IsHom H l →
  KerExpStar H (ofChar 1) (idem p f τ) l → ∀ s, Over f s τ → HasWt l s 0
end
end ArtinGalois.DualNumberFamilyDerivative
namespace ArtinGalois.PadicHodgeTateDualityStatements
def ExpInjectiveDualAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.ExpInjS q _
def HomDualExpKernelCriterionAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.DualNumberFamilyDerivative.HomDualExpKernelCriterion q _
def TangentStepOfExpInjective : Prop := ExpInjectiveDualAllPrimes → HomDualExpKernelCriterionAllPrimes → TangentStepOfInputsAllPrimes
end ArtinGalois.PadicHodgeTateDualityStatements
