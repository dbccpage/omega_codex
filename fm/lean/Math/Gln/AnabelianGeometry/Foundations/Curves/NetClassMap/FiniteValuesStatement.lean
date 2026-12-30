import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def NetKeyRelation : Prop :=
  ∀ (p l n : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (be : HPlace k F ≃ HPlace k' F') (mp : WGa k F n →+ Pic k' F') (y : F) (Z B₀ : HDiv k F) (g : F)
    (W : HDiv k F) (N : VectorNetData k) (φ : N.X → HPlace k F), NetStandingData p l n be mp y Z B₀ g W N φ →
    ∃ r : MvPolynomial (Fin 3 ⊕ Fin 3) k, r ≠ 0 ∧ ∀ s, MvPolynomial.eval s N.De ≠ 0 →
      ∃ Sg : Set (Pic k' F'), Sg.Finite ∧ ∀ s', MvPolynomial.eval s' N.De ≠ 0 →
        E3t n mp y g s - E3t n mp y g s' ∉ Sg → MvPolynomial.eval (Sum.elim s s') r = 0

def E3ValsOf : Prop := NetKeyRelation → E3Vals

theorem e3Vals_of (hK : NetKeyRelation) (hO : E3ValsOf) : E3Vals := hO hK

end G
end PadicSections

end
