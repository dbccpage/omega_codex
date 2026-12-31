import Gln.ArtinConjecture.AllFields.GammaSpaces.Foundations.Operations
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

structure StableTheory (p : ℕ) [Fact p.Prime] where
  H : ℤ → GSp ⥤ ModuleCat.{0} ℤ_[p]
  finitary : ∀ i, PreservesFilteredColimitsOfSize.{0, 0} (H i)
  torsion : ∀ i X (x : (H i).obj X), ∃ a : ℕ, p ^ a • x = 0
  acyclic : ∀ i {X}, Acyclic (ZMod p) X → Subsingleton ((H i).obj X)
  isIso : ∀ i {X Y} {f : X ⟶ Y}, IsEqv (ZMod p) f → IsIso ((H i).map f)
  δ : ∀ {A B C D : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f], IsPushout f g u v →
    ∀ i, (H (i + 1)).obj D ⟶ (H i).obj A
  δ_natural : ∀ {A B C D A' B' C' D' : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] (s : IsPushout f g u v)
    {f' : A' ⟶ B'} {g' : A' ⟶ C'} {u' : B' ⟶ D'} {v' : C' ⟶ D'} [Mono f'] (s' : IsPushout f' g' u' v')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D'), f ≫ b = a ≫ f' → g ≫ c = a ≫ g' → u ≫ d = b ≫ u' → v ≫ d = c ≫ v' →
    ∀ i, δ s i ≫ (H i).map a = (H (i + 1)).map d ≫ δ s' i
  exact₁ : ∀ {A B C D : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] (s : IsPushout f g u v) i x,
    (H i).map f x = 0 ∧ (H i).map g x = 0 ↔ ∃ w, δ s i w = x
  exact₂ : ∀ {A B C D : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f], IsPushout f g u v → ∀ i y z,
    (H i).map u y = (H i).map v z → ∃ x, (H i).map f x = y ∧ (H i).map g x = z
  exact₃ : ∀ {A B C D : GSp} {f : A ⟶ B} {g : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D} [Mono f] (s : IsPushout f g u v) i w,
    δ s i w = 0 ↔ ∃ y z, (H (i + 1)).map u y + (H (i + 1)).map v z = w

end ArtinAllFields.GammaSpaceModel
