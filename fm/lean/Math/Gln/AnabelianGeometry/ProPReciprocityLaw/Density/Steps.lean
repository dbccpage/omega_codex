import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open Filter Module

section
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
  (X : Curve p (PadicAlgCl p) P)

def memberMatrix {t : Character p P} {r : ℕ} (b : Basis (Fin r) (PadicAlgCl p) (Member t))
    (σ : PadicAlgCl p ≃+* PadicAlgCl p) : Matrix (Fin r) (Fin r) (PadicAlgCl p) :=
  LinearMap.toMatrix b b (memberAction t (X.aut σ))

structure HasBigMonodromy : Prop where
  irreducible : ∀ᶠ t in generic p P, ActsIrreducibly t (localGalois p) X.aut
  full : ∀ᶠ t in generic p P, ∀ (r : ℕ) (b : Basis (Fin r) (PadicAlgCl p) (Member t)),
    Count.IsFull (localGalois p) (memberMatrix X b)
  not_linked : ∃ᶠ τ in localGalois p, IsInertial τ ∧ ∀ i > 0, ∀ᶠ t in generic p P,
    ∀ (r : ℕ) (b : Basis (Fin r) (PadicAlgCl p) (Member t)),
      ¬ Count.IsLinked (localGalois p) (memberMatrix X b) (Count.shift τ i (memberMatrix X b))

end

def LocalBigMonodromy : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (X : Curve p (PadicAlgCl p) P),
    p ≠ 2 → IsDeep X g → HasBigMonodromy X

def Clifford : Prop :=
  ∀ (p r : ℕ) (k G : Type) [Field k] [IsAlgClosed k] [CharZero k] [Group G] (H : Subgroup G) [H.Normal]
    [H.FiniteIndex] (ρ : G →* Matrix (Fin r) (Fin r) k), p.Prime → p ∣ r → 0 < r → IsPGroup p (G ⧸ H) →
    HasGram (adjoint fun γ => (ρ γ).trace) (r ^ 2 - 1) .univ →
    Submodule.span k (ρ '' H) = ⊤ ∧ Count.IsFull (𝓟 (H : Set G)) ρ ∧
      ∀ ρ' : G →* Matrix (Fin r) (Fin r) k, Count.IsLinked (𝓟 (H : Set G)) ρ ρ' →
        adjoint (fun γ => (ρ γ).trace) = adjoint fun γ => (ρ' γ).trace

end MainClauses.AnabelianReciprocity.ProP.Density
