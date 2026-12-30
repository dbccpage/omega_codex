import Gln.AnabelianGeometry.TeichmullerForms.Statement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms
open scoped ENNReal

variable {g : ℕ} {P : ProfiniteGrp.{0}}

def MarkedCurve.Equivalent (X Y : MarkedCurve g P) : Prop :=
  ∃ s : Finset Qbar, ∀ σ : Qbar ≃+* Qbar, (∀ c ∈ s, σ c = c) →
    ∃ α e e', X.Induces X e α σ ∧ Y.Induces Y e' α σ

namespace Rigidity

def MochizukiProPIsomorphism (p : ℕ) : Prop :=
  ∀ (g : ℕ) (P : ProfiniteGrp.{0}), 2 ≤ g → IsProSurfaceGroup p g P →
    ∀ X Y : MarkedCurve g P, X.Equivalent Y → X.Isomorphic Y

variable (g P)

structure FormsAreNormed (k : ℕ) : Prop where
  cuspForm : ∀ f ∈ cuspForms g P k, IsCuspForm k f ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]), supNorm ι f < ∞
  isBounded : ∀ (X : MarkedCurve g P) (q : X.Frame), (evaluation k X q).IsBounded

structure EvaluationsSpan (k : ℕ) : Prop where
  mem_span : ∀ Λ : Functional g P k, Λ.HasFiniteHeight →
    Λ ∈ Submodule.span Qbar {Λ | ∃ (X : MarkedCurve g P) (q : X.Frame), Λ = evaluation k X q}
  independent : ∀ (n : ℕ) (X : Fin n → MarkedCurve g P) (q : ∀ i, (X i).Frame),
    (∀ i j, (X i).Isomorphic (X j) → i = j) → LinearIndependent Qbar fun i => evaluation k (X i) (q i)

end Rigidity
end MainClauses.AnabelianReciprocity.Forms
