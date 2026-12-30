import Mathlib

namespace PadicSections
namespace G
namespace LabelledGroupData

structure Dat (Q : Type) [Group Q] where
  Gp : Type
  [grp : Group Gp]
  stab : ℕ → Set (Subgroup Gp)
  nu : Gp →* Q
  can : ℕ → Set Gp
  rk : Subgroup Gp → ℕ

attribute [instance] Dat.grp

variable {Q : Type} [Group Q]

def Keeps (D D' : Dat Q) (e : D.Gp ≃* D'.Gp) : Prop :=
  (∀ i (H : Subgroup D.Gp), H ∈ D.stab i ↔ H.map e.toMonoidHom ∈ D'.stab i) ∧
  (∃ q : Q, ∀ x, D'.nu (e x) = q * D.nu x * q⁻¹) ∧
  (∀ i x, x ∈ D.can i ↔ e x ∈ D'.can i) ∧
  (∀ H : Subgroup D.Gp, D'.rk (H.map e.toMonoidHom) = D.rk H)

def IsoSet (D D' : Dat Q) : Set (D.Gp ≃* D'.Gp) := {e | Keeps D D' e}

def Same (D D' : Dat Q) : Prop := (IsoSet D D').Nonempty

end LabelledGroupData
end G
end PadicSections
