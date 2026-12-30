import Gln.GaussianModel.Cohomology.Classes.Sheaf.Defs

namespace RamanujanBound.Variety.Rep
open CategoryTheory
variable {k : Type} [Field k] {X : Variety k} {Λ : Type} [Ring Λ] [Algebra k Λ]

structure SheafExact {E F G : X.Rep Λ} (u : E ⟶ F) (v : F ⟶ G) : Prop where
  zero (m : E) : v (u m) = 0
  exact : X.ExactOn .univ u.hom v.hom

def NoExtTwo (Q N : X.Rep Λ) : Prop := ∀ ⦃A B C : X.Rep Λ⦄ (i : N ⟶ A) (d : A ⟶ B) (p : B ⟶ C) (u : Q ⟶ C),
  X.InjOn .univ i.hom → SheafExact i d → SheafExact d p → X.SurjOn .univ p.hom →
    ∃ (Ω L : X.Rep Λ) (j : Ω ⟶ L) (q : L ⟶ Q) (f : Ω ⟶ A) (g : L ⟶ B),
      X.InjOn .univ j.hom ∧ SheafExact j q ∧ X.SurjOn .univ q.hom ∧ (∀ m, g (j m) = d (f m)) ∧ ∀ m, p (g m) = u (q m)

def Unobstructed (M : X.Rep Λ) : Prop := ∀ ⦃B₂ B₁ B₀ : X.Rep Λ⦄ [CategoryTheory.Projective B₀] (e : B₂ ⟶ B₁) (d : B₁ ⟶ B₀) (p : B₀ ⟶ M) (γ : B₂ ⟶ M),
  SheafExact e d → SheafExact d p → X.SurjOn .univ p.hom → (∀ g, B₀.deg g = ⊥ ∨ M.cohomologyDegreePart 1 g = ⊥) → (∀ m, e m = 0 → γ m = 0) →
    ∃ η : B₁ ⟶ M.H 0, ∀ m, η (e m) = X.toH M (γ m)

end RamanujanBound.Variety.Rep
