import Gln.AnabelianGeometry.TeichmullerForms.Prym.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Generic
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli

variable (p : ℕ) [Fact p.Prime] (g : ℕ) (P : ProfiniteGrp.{0})

def LargeRamification : Prop :=
  ∀ m : ℕ, ∃ N : OpenNormalSubgroup P, ∀ N' ≤ N, ∀ (n : ℕ) (U : Chart Qbar g (Deck N') n) e, m ≤ U.index e

def TorelliLevels : Prop :=
  ∀ N₀ : OpenNormalSubgroup P, ∃ N ≤ N₀, (∀ α : P ≃ₜ* P, ∀ γ ∈ N, α γ ∈ N) ∧
    ∃ Λ : Subgroup (Deck N), SatisfiesTorelli Λ g ∧ ∃ γ : Deck N, γ ^ 2 ∉ Λ

end MainClauses.AnabelianReciprocity.Forms.Prym
