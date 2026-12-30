import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.LargeGroup

noncomputable section

namespace PadicSections
namespace G
namespace AddL

open TensorProduct

variable {k0 : Type} [Field k0]
variable {V E Hg : Type} [AddCommGroup V] [Module k0 V] [AddCommGroup E] [Module k0 E] [Group Hg]

def finPowerAction (m : ℕ) (rE : Hg →* (E ≃ₗ[k0] E)) (g : Hg) : (Fin m → E) →ₗ[k0] (Fin m → E) :=
  (LinearEquiv.piCongrRight fun _ : Fin m => rE g).toLinearMap

def diagonalTensorAction (m : ℕ) (rE : Hg →* (E ≃ₗ[k0] E)) (rV : Hg →* (V ≃ₗ[k0] V)) (g : Hg) :
    (Fin m → E) ⊗[k0] V →ₗ[k0] (Fin m → E) ⊗[k0] V :=
  TensorProduct.map (finPowerAction m rE g) (rV g).toLinearMap

def StT (m : ℕ) (rE : Hg →* (E ≃ₗ[k0] E)) (rV : Hg →* (V ≃ₗ[k0] V))
    (Ga : Submodule k0 ((Fin m → E) ⊗[k0] V)) : Prop :=
  ∀ g, ∀ z ∈ Ga, diagonalTensorAction m rE rV g z ∈ Ga

def MxV (m : ℕ) (M : Submodule k0 (Fin m → E)) : Submodule k0 ((Fin m → E) ⊗[k0] V) :=
  LinearMap.range (TensorProduct.map M.subtype (LinearMap.id : V →ₗ[k0] V))

def WkT (m : ℕ) (S : Subgroup (V ≃ₗ[k0] V)) (rE : Hg →* (E ≃ₗ[k0] E)) (rV : Hg →* (V ≃ₗ[k0] V))
    (Ep : Submodule k0 E) : Prop :=
  ∀ Ga : Submodule k0 ((Fin m → E) ⊗[k0] V), StT m rE rV Ga →
  ∃ Mm Mp : Submodule k0 (Fin m → E), StE m rE Mm ∧ StE m rE Mp ∧ Mm ≤ Mp ∧ Ga ≤ MxV m Mp ∧
    (∃ Φ : Set (Ep →ₗ[k0] (Fin m → E)), (∀ φ ∈ Φ, IsEquivariantMap₂ m rE Ep φ) ∧ Mm = ⨆ φ ∈ Φ, LinearMap.range φ) ∧
    ∃ N : Subgroup Hg, Lge S rV N ∧ (∀ g ∈ N, ∀ x ∈ Mp, finPowerAction m rE g x - x ∈ Mm) ∧
      ∀ g ∈ N, ∀ z ∈ Ga ⊔ MxV m Mm, diagonalTensorAction m rE rV g z - z ∈ Ga

def StableSubspacesEndInvariant (rE : Hg →* (E ≃ₗ[k0] E)) (rV : Hg →* (V ≃ₗ[k0] V)) : Prop :=
  ∀ m (Ga : Submodule k0 ((Fin m → E) ⊗[k0] V)), StT m rE rV Ga →
    ∀ φ : Module.End k0 V, ∀ z ∈ Ga, TensorProduct.map LinearMap.id φ z ∈ Ga

end AddL

def StableSubspaceTensorEndInvariant : Prop :=
  ∀ (k0 : Type) [Field k0] (V E Hg : Type) [AddCommGroup V] [Module k0 V] [AddCommGroup E] [Module k0 E]
    [Group Hg] (S : Subgroup (V ≃ₗ[k0] V)), AddL.SAx V S → FiniteDimensional k0 E →
  ∀ (rE : Hg →* (E ≃ₗ[k0] E)) (rV : Hg →* (V ≃ₗ[k0] V)) (Ep : Submodule k0 E),
    (∀ g, ∀ x ∈ Ep, rE g x ∈ Ep) → (∀ m, AddL.WkT m S rE rV Ep) → AddL.StableSubspacesEndInvariant rE rV

end G
end PadicSections
