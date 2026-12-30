import Mathlib

namespace PadicSections
namespace G.SL2CongruenceUnipotents
open Matrix

variable (A : Type) [CommRing A]

def gam (I : Ideal A) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) A) :=
  (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker

def unip (q : Ideal A) : Set (Matrix.SpecialLinearGroup (Fin 2) A) :=
  {g | ∃ b ∈ q, (g : Matrix (Fin 2) (Fin 2) A) = !![1, b; 0, 1]} ∪
  {g | ∃ b ∈ q, (g : Matrix (Fin 2) (Fin 2) A) = !![1, 0; b, 1]}

def elem (q : Ideal A) : Subgroup (Matrix.SpecialLinearGroup (Fin 2) A) := Subgroup.closure (unip A q)

end G.SL2CongruenceUnipotents

open G.SL2CongruenceUnipotents in
def CongruenceSubgroupFixesUniqueFixedPoint : Prop :=
  ∀ (l p : ℕ), l.Prime → p.Prime → p ≠ l →
    ∀ (X : Type) [MulAction (gam (Localization.Away (l : ℤ)) (Ideal.span {(p : Localization.Away (l : ℤ))})) X]
      (x : X),
      (∀ g : gam (Localization.Away (l : ℤ)) (Ideal.span {(p : Localization.Away (l : ℤ))}),
          (g : Matrix.SpecialLinearGroup (Fin 2) (Localization.Away (l : ℤ))) ∈
            elem (Localization.Away (l : ℤ)) (Ideal.span {(p : Localization.Away (l : ℤ))}) → g • x = x) →
      (∀ q : Ideal (Localization.Away (l : ℤ)), q ≠ ⊥ → q ≤ Ideal.span {(p : Localization.Away (l : ℤ))} →
        ∀ y : X, (∀ g : gam (Localization.Away (l : ℤ)) (Ideal.span {(p : Localization.Away (l : ℤ))}),
          (g : Matrix.SpecialLinearGroup (Fin 2) (Localization.Away (l : ℤ))) ∈
            elem (Localization.Away (l : ℤ)) q → g • y = y) → y = x) →
      ∀ g : gam (Localization.Away (l : ℤ)) (Ideal.span {(p : Localization.Away (l : ℤ))}), g • x = x

end PadicSections
