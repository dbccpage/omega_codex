import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.Defs
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

structure Ladders (S : Type) (p : ℕ) (κ : Type) [Field κ] (n : ℕ) where
  X (k : ℕ) : KSp κ (ℕ × SingleObj (LayerGroup S (p ^ k)))
  isMod : ∀ k ≤ n, IsMod p (X k)
  linked : ∀ k < n, Linked p (fun c : ℕ => cyc (Mid.c S (step p k)) ⋙ Prod.sectR c _)
    ((scalarDiagramRestriction κ ((𝟭 ℕ).prod (Mid.down S (step p k)).toFunctor)).obj (X k))
    ((scalarDiagramRestriction κ ((𝟭 ℕ).prod (Mid.up S (step p k)).toFunctor)).obj (X (k + 1)))

def InRange (p : ℕ) {I : Type} [SmallCategory I] (X : I ⥤ GSp) (a b : ℕ) : Prop :=
  ∀ i, i < a ∨ b < i → ∀ x, IsZero ((H (ZMod p) i).obj (X.obj x))

variable {S : Type} {p : ℕ} {κ : Type} [Field κ] {n : ℕ}

abbrev Ladder.obj (L : Ladder S p κ n) (k : ℕ) : GSp := (L.X k).obj (.star _, .star _)

def Ladder.map (L : Ladder S p κ n) {k : ℕ} (t : Lat S (p ^ k)) (a : κˣ) : L.obj k ⟶ L.obj k :=
  (L.X k).map (X := (.star _, .star _)) (Y := (.star _, .star _)) ((SemidirectProduct.inl t : LayerGroup S (p ^ k)), a)

abbrev Ladders.obj (L : Ladders S p κ n) (k c : ℕ) : GSp := (L.X k).obj ((c, .star _), .star _)

def Ladders.map (L : Ladders S p κ n) {k c c' : ℕ} (h : c ≤ c') (t : Lat S (p ^ k)) (a : κˣ) : L.obj k c ⟶ L.obj k c' :=
  (L.X k).map (X := ((c, .star _), .star _)) (Y := ((c', .star _), .star _)) ((homOfLE h, (SemidirectProduct.inl t : LayerGroup S (p ^ k))), a)

end ArtinAllFields.GammaSpaceModel
