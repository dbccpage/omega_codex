import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.Defs

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

def MVm : Prop :=
  ∀ p l : ℕ, p.Prime → l.Prime → l ≠ p →
  ∃ (K : Type) (_ : Field K) (_ : CharP K p) (k : Type) (_ : Field k) (_ : Algebra K k)
    (_ : IsAlgClosure K k) (F : Type) (_ : Field F) (_ : Algebra k F) (A : Type)
    (_ : Field A) (_ : Algebra F A) (F₀ : Subfield F) (g : ℕ),
    (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) ∧ PadicSections.G.twBase k F A l ∧
    ZarhinThetaJacobians.Kf (k := k) K F₀ ∧ IsGenus k F g ∧ 2 ≤ g ∧ IsNonIsotrivial k F

def IdentityOverAndOpen : Prop :=
  ∀ (k F A : Type) [Field k] [Field F] [Algebra k F] [Field A] [Algebra F A] (l : ℕ)
    (F₀ : Subfield F),
    OvG A A l (MonoidHom.id (PiG k A l F₀)) ∧ OpG A A l (MonoidHom.id (PiG k A l F₀))

end PadicSections.G.Mv
