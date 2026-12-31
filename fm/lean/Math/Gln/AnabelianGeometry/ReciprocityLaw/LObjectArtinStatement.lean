import Gln.AnabelianGeometry.ReciprocityLaw.LObjectStatement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Matrix Polynomial
open scoped PowerSeries

def cochainDifferential {G M : Type} [AddCommGroup M] {i : ℕ} (f : (Fin i → G) → M)
    (x : Fin (i + 1) → G) : M := ∑ j : Fin (i + 1), (-1) ^ j.val • f (x ∘ j.succAbove)

namespace Extension
variable {K : Type} [Field K] (X : Extension K) {k : Type} [NormedField k] {d : ℕ}
  (η : X.E →* Matrix (Fin d) (Fin d) k)

def cochains (i : ℕ) : Set ((Fin (i + 1) → X.Δ) → Fin d → k) :=
  {f | Continuous f ∧ ∀ x (g : X.Δ), f (fun j => x j * g) = f x ᵥ* η g}

def cocycles (i : ℕ) : Set ((Fin (i + 1) → X.Δ) → Fin d → k) :=
  {f ∈ X.cochains η i | cochainDifferential f = 0}

def coboundaries : ∀ i : ℕ, Set ((Fin (i + 1) → X.Δ) → Fin d → k)
  | 0 => {0}
  | i + 1 => cochainDifferential '' X.cochains η i

def HasCohomologyPolynomial (i : ℕ) (e : X.E) (Q : k[X]) : Prop :=
  ∃ (n : ℕ) (b : Fin n → (Fin (i + 1) → X.Δ) → Fin d → k) (M : Matrix (Fin n) (Fin n) k),
    (∀ j, b j ∈ X.cocycles η i) ∧
    (∀ f ∈ X.cocycles η i, ∃! c : Fin n → k, f - ∑ j, c j • b j ∈ X.coboundaries η i) ∧
    (∀ j, (fun x => b j (MulAut.conjNormal e ∘ x) ᵥ* η e) - ∑ m, M m j • b m ∈ X.coboundaries η i) ∧
    M.charpolyRev = Q

end Extension

def LObjectArtinValues : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] [LinearOrder (Place K)] (e : Place K → X.E) x,
    X.IsLObject (ℓ := ℓ) (X.proj ∘ e) x →
  ∀ (k : Type) [NormedField k] [NormedAlgebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k] [Algebra ℤ_[ℓ] k]
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] k] (N : OpenNormalSubgroup X.E) (d : ℕ)
    (η : X.E ⧸ N.toSubgroup →* Matrix (Fin d) (Fin d) k),
  ∃ Q : Place K → Fin 3 → k[X],
    (∀ v (i : Fin 3), X.HasCohomologyPolynomial (η.comp (QuotientGroup.mk' _)) i (e v) (Q v i)) ∧
    HasValue x (MonoidAlgebra.lift ℤ_[ℓ] _ _ η ∘ CompletedGroupRing.component ℓ N)
      (eulerProduct fun v => (Q v 1 : k⟦X⟧) * ((Q v 0 : k⟦X⟧) * (Q v 2 : k⟦X⟧))⁻¹)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
