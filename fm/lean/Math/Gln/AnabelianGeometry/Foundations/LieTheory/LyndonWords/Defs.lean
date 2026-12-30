import Mathlib

namespace PadicSections
namespace G

def LyndonWordBrackets.IsLyndon {X : Type} [LinearOrder X] (w : List X) : Prop :=
  w ≠ [] ∧ ∀ k, 0 < k → k < w.length → w < w.drop k

open Classical in
noncomputable def LyndonWordBrackets.split {X : Type} [LinearOrder X] (w : List X) : ℕ :=
  if h : ∃ k, 0 < k ∧ k < w.length ∧ LyndonWordBrackets.IsLyndon (w.drop k) then Nat.find h else 1

noncomputable def LyndonWordBrackets.standardBracketAux {X : Type} [LinearOrder X] {L : Type} [LieRing L] (f : X → L) :
    ℕ → List X → L
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, [x] => f x
  | n + 1, w@(_ :: _ :: _) => ⁅LyndonWordBrackets.standardBracketAux f n (w.take (LyndonWordBrackets.split w)), LyndonWordBrackets.standardBracketAux f n (w.drop (LyndonWordBrackets.split w))⁆

noncomputable def LyndonWordBrackets.std {X : Type} [LinearOrder X] {L : Type} [LieRing L] (f : X → L)
    (w : List X) : L :=
  LyndonWordBrackets.standardBracketAux f w.length w

def LyndonWordBrackets.D (R : Type) [CommRing R] {X : Type} {L : Type} [LieRing L] [LieAlgebra R L]
    (f : X → L) : ℕ → Submodule R L
  | 0 => ⊥
  | 1 => Submodule.span R (Set.range f)
  | j + 2 => Submodule.span R {c | ∃ x, ∃ b ∈ LyndonWordBrackets.D R f (j + 1), c = ⁅f x, b⁆}

noncomputable def LyndonWordBrackets.coeff (R : Type) [CommRing R] {X : Type} (a : FreeAlgebra R X)
    (u : List X) : R :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid a : MonoidAlgebra R (FreeMonoid X)).coeff (FreeMonoid.ofList u)

end G
end PadicSections
