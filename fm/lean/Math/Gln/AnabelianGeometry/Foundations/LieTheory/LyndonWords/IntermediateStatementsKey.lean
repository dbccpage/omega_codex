import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.Statements

attribute [local instance 100] LieRing.ofAssociativeRing

namespace PadicSections
namespace G

def LyndonWordBrackets.FactSt : Prop :=
  ∀ (X : Type) [LinearOrder X] (w : List X), LyndonWordBrackets.IsLyndon w → 2 ≤ w.length →
    0 < LyndonWordBrackets.split w ∧ LyndonWordBrackets.split w < w.length ∧ LyndonWordBrackets.IsLyndon (w.take (LyndonWordBrackets.split w)) ∧
      LyndonWordBrackets.IsLyndon (w.drop (LyndonWordBrackets.split w)) ∧ w.take (LyndonWordBrackets.split w) < w.drop (LyndonWordBrackets.split w)

def LyndonWordBrackets.KeySt : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [LinearOrder X] (L : Type) [LieRing L] [LieAlgebra R L]
    (f : X → L) (l m : List X), LyndonWordBrackets.IsLyndon l → LyndonWordBrackets.IsLyndon m → l < m →
    ⁅LyndonWordBrackets.std f l, LyndonWordBrackets.std f m⁆ ∈
      Submodule.span R (LyndonWordBrackets.std f '' {w | LyndonWordBrackets.IsLyndon w ∧ w.length = l.length + m.length})

end G
end PadicSections
