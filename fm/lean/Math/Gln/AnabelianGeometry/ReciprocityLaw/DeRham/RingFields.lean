import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GlobalStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open NumberField Filter

variable {p : ℕ} [Fact p.Prime] (P : DeRhamRing p) (L : Type) [Field L] [NumberField L]

def FontaineMazurOver : Prop :=
  ∀ (n : ℕ) (t : AbelianCuspForms.Rep L p n), AbelianCuspForms.Irreducible t →
    (∀ᶠ v : Place L in cofinite, ∀ σ, IsInertia v σ → t σ = 1) → IsDeRhamEverywhere P (dual t) →
    (∀ e h, HasWeights (dual t) e h → ∀ a ∈ h, a = 0 ∨ a = 1) →
    (∃ U : Subgroup (GaloisGroup L), U.FiniteIndex ∧ ∃ w ≤ 1, ∀ σ ∈ U, (t σ).val =
      ((cyclotomicCharacter _ p σ.toRingEquiv : ℤ_[p]) : ℚ_[p]) ^ (w : ℕ) • 1) ∨ Galois.IsAbelianRep t

def ConstituentsAreDeRhamOver : Prop :=
  ∀ (n d : ℕ) (t : AbelianCuspForms.Rep L p n) (A : AbelianCuspForms.Pair L (PadicAlgCl p)),
    AbelianCuspForms.Constituent A.A A.φ d t →
    IsDeRhamEverywhere P (dual t) ∧ ∀ e, ∃ h, HasWeights (dual t) e h ∧ ∀ a ∈ h, a = 0 ∨ a = 1

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
