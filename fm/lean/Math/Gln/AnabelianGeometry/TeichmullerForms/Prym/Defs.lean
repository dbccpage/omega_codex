import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Chart
import Gln.AnabelianGeometry.TeichmullerForms.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Series Polynomial

variable {G : Type} [Group G] (Λ : Subgroup G)

def prymPart (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] : Submodule R M :=
  ⨅ γ ∉ Λ, LinearMap.ker (∑ j ∈ Finset.range (Nat.card G), DistribSMul.toLinearMap R M (γ ^ j))

theorem mem_prymPart {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DistribMulAction G M]
    [SMulCommClass G R M] {u : M} :
    u ∈ prymPart Λ R M ↔ ∀ γ ∉ Λ, ∑ j ∈ Finset.range (Nat.card G), γ ^ j • u = 0 := by
  simp [prymPart]

variable [Fintype G] {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

def prymDifferentials (W : Cover G n A) : Submodule A (Series G n A) :=
  W.differentials 1 ⊓ prymPart Λ A _

def HasNoResidues (W : Cover G n ℂ) : Prop :=
  ∀ u ∈ prymDifferentials Λ W, ∀ w ∈ W.fractions, IsIntegral W.ring w → residue (u * w) = 0

def IsStationary (W : Cover G n A) (t : A →+* B) (δ : A →+ B) : Prop :=
  ∀ u ∈ prymDifferentials Λ W, ∃ f ∈ (W.map t).fractions,
    mapCoeff δ u - Series.deriv f ∈ prymDifferentials Λ (W.map t)

structure SatisfiesTorelli (g : ℕ) : Prop where
  normal : Λ.Normal
  hasNoResidues : ∀ (n : ℕ) (W : Cover G n ℂ) (Δ : ℂ[X]), W.IsStable g Δ → HasNoResidues Λ W
  lifts : ∀ (n : ℕ) (U : Chart Qbar g G n) (ι : Qbar →+* ℂ) (δ : U.A →ₗ[Qbar] Qbar),
    (∀ a b, δ (a * b) = δ a * U.centre b + U.centre a * δ b) →
    IsStationary Λ U.cover (ι.comp (U.centre : U.A →+* Qbar)) (ι.toAddMonoidHom.comp δ.toAddMonoidHom) →
      ∃ ξ ∈ degreeLE G n ℂ 2,
        U.cover.Lifts (ι.comp (U.centre : U.A →+* Qbar)) (ι.toAddMonoidHom.comp δ.toAddMonoidHom) ξ

end MainClauses.AnabelianReciprocity.Forms.Prym
