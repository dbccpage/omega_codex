import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AbelianHurwitz.Statements

noncomputable section

namespace PadicSections
namespace G

open B

def KummerIntermediateFieldChain : Prop :=
  ∀ (k E E' : Type) [Field k] [Field E] [Field E'] [Algebra k E] [Algebra k E'] [Algebra E E']
    [IsScalarTower k E E'] (p l : ℕ), IsAlgClosed k → p.Prime → CharP k p → l.Prime → l ≠ p →
    FiniteDimensional E E' → IsGalois E E' →
    (∀ σ τ : E' ≃ₐ[E] E', σ * τ = τ * σ) → (∀ σ : E' ≃ₐ[E] E', σ ^ l = 1) →
    ∃ (r : ℕ) (K : ℕ → IntermediateField E E'), K 0 = ⊥ ∧ K r = ⊤ ∧
      Module.finrank E E' = l ^ r ∧
      ∀ i < r, ∃ hle : K i ≤ K (i + 1),
        letI := (IntermediateField.inclusion hle).toAlgebra;
        ∃ (y : K (i + 1)) (f : (K i)ˣ), y ^ l = algebraMap (K i) (K (i + 1)) (f : K i) ∧
          IntermediateField.adjoin (K i) {y} = ⊤ ∧ f ∉ twPow (K i) l

end G
end PadicSections
