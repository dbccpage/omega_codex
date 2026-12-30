import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.SingleBlockDefs
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.P3_11
namespace KosD

def gE {n : ℕ} (k l : Fin n) (s : ℂ) : GL (Fin n) ℂ :=
  if h : IsUnit (1 + s • Matrix.single k l (1 : ℂ)).det then Matrix.nonsingInvUnit _ h else 1

def cjE {n : ℕ} (g : GL (Fin n) ℂ) (k l : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  (g : Matrix (Fin n) (Fin n) ℂ) * Matrix.single k l (1 : ℂ) * ((g⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)

def derivElementaryMatrix {n d : ℕ} (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (k l : Fin n) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun r c => deriv (fun s : ℂ => ξ (gE k l s) r c) 0

def dE {n d : ℕ} (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (k l : Fin n) : Module.End ℂ (Fin d → ℂ) :=
  Matrix.toLin' (derivElementaryMatrix ξ k l)

end KosD

open KosD

def DerivativeConj : Prop :=
  ∀ (n d : ℕ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (lam : Fin n → ℤ), DefiniteUnitaryGroup.IsHighestWeightRep lam ξ →
    ∀ (g : GL (Fin n) ℂ) (k l : Fin n),
      ξ g * derivElementaryMatrix ξ k l * ξ g⁻¹ =
        ∑ p, ∑ q, cjE g k l p q •
          derivElementaryMatrix ξ p q

def DerGl : Prop :=
  ∀ (n d : ℕ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (lam : Fin n → ℤ), DefiniteUnitaryGroup.IsHighestWeightRep lam ξ →
    (∀ (g : GL (Fin n) ℂ) (k l : Fin n),
      ξ g * derivElementaryMatrix ξ k l * ξ g⁻¹ =
        ∑ p, ∑ q, cjE g k l p q •
          derivElementaryMatrix ξ p q) →
    KosA.GlRel (dE ξ)

def DerivativeHighestWeightVector : Prop :=
  ∀ (n d : ℕ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (lam : Fin n → ℤ), DefiniteUnitaryGroup.IsHighestWeightRep lam ξ →
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ (∀ k, dE ξ k k v = (lam k : ℂ) • v) ∧ ∀ k l, k < l → dE ξ k l v = 0

def DerivativeIrreducible : Prop :=
  ∀ (n d : ℕ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (lam : Fin n → ℤ), DefiniteUnitaryGroup.IsHighestWeightRep lam ξ →
    ∀ U : Submodule ℂ (Fin d → ℂ), (∀ k l, ∀ u ∈ U, dE ξ k l u ∈ U) → U = ⊥ ∨ U = ⊤

def DerivativeHighestWeightModule : Prop :=
  ∀ (n d : ℕ) (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (lam : Fin n → ℤ), DefiniteUnitaryGroup.IsHighestWeightRep lam ξ →
    KosA.GlRel (dE ξ) ∧ KosA.IsIrreducibleHighestWeight (dE ξ) lam

def DerivativeModuleReduction : Prop := DerivativeConj → DerGl → DerivativeHighestWeightVector → DerivativeIrreducible → DerivativeHighestWeightModule

end ArtinAllFieldsProofs.P3_11
