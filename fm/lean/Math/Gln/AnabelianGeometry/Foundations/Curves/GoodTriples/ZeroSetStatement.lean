import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.OddCharacteristicHypothesis
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def BihomogeneousCriterion : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field k'] [IsAlgClosed k'] [CharP k' p] [Field F'] [Algebra k' F'],
    p.Prime → p ≠ 2 → l.Prime → (l : k) ≠ 0 → (∃ a : ℕ, n = l ^ a) → p < n →
    IsFunField k F → IsFunField k' F' →
    ∀ (β : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F'), TIn p l n β mp →
    ∀ (X₁ : WGa k F n) (Ga Gb : HDiv k F) (ra rb : ℕ) (fa : Fin ra → F) (fb : Fin rb → F),
    ∃ T : Set (MvPolynomial (Fin ra ⊕ Fin rb) k), (∀ h ∈ T, JBiHom h) ∧
      ∀ (si : Fin ra → k) (si' : Fin rb → k) (Da Db : HDiv k F)
        (ha : (Da, (0 : HDiv k F)) ∈ WGa k F n) (hb : (Db, (0 : HDiv k F)) ∈ WGa k F n),
        (LinearSystemMember fa si) ≠ 0 → IsDivOf k F (LinearSystemMember fa si) Da → 0 ≤ Da + Ga →
          (∀ V, (Da + Ga) V ≤ 1) →
        (LinearSystemMember fb si') ≠ 0 → IsDivOf k F (LinearSystemMember fb si') Db → 0 ≤ Db + Gb →
          (∀ V, (Db + Gb) V ≤ 1) →
        (ClassHasNoGoodReducedPair p l n (mp X₁ + mp ⟨_, ha⟩ - mp ⟨_, hb⟩) ↔
          ∀ h ∈ T, MvPolynomial.eval (Sum.elim si si') h = 0)

end G
end PadicSections

end
