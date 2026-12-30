import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.Basic
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

structure Rho (G : Type) [Group G] (N : ℕ) where
  E : GSp × SingleObj G ⥤ GSp
  η : CategoryTheory.Prod.fst _ _ ⟶ E
  shifted (R : Type) [CommRing R] : Shifted N (fun i => CategoryTheory.Prod.fst _ _ ⋙ H R i) fun i => E ⋙ H R i
  hmg {p : ℕ} [Fact p.Prime] {κ I R : Type} [Field κ] [CharP κ p] [PerfectRing κ p] [SmallCategory I] [CommRing R]
    (q : I ⥤ SingleObj G) (X : KSp κ I) {χ : κˣ →* R} (_ : IsTeich p χ) :
    Shifted N (homologyDiagram ((diagramTwistedChains χ I).obj X)) (homologyDiagram ((diagramTwistedChains χ I).obj ((Lim.twistAlong E q).obj X)))
  equivalence_map (p : ℕ) {J : Type} [SmallCategory J] {X Y : J ⥤ GSp × SingleObj G} (f : X ⟶ Y) :
    Lim.IsTateEquivalence p (Functor.whiskerRight f E) ↔ Lim.IsTateEquivalence p (Functor.whiskerRight f (CategoryTheory.Prod.fst _ _))
  equivalence_unit₂ (p : ℕ) [Fact p.Prime] {Γ : Type} [Group Γ] (X : SingleObj Γ ⥤ GSp × SingleObj G) :
    (X ⋙ CategoryTheory.Prod.snd _ _).Faithful → (∃ d, ∀ n, d < n → IsZero ((H (ZMod p) n).obj (X.obj (.star _)).1)) →
    Lim.IsTateEquivalence p (X.whiskerLeft η)

def Rho.euler {G κ I : Type} [Group G] [Field κ] [SmallCategory I] {N : ℕ} (ρ : Rho G N) (q : I ⥤ SingleObj G) (X : KSp κ I) :
    X ⟶ (Lim.twistAlong ρ.E q).obj X := (Functor.prod' X (CategoryTheory.Prod.fst _ _ ⋙ q)).whiskerLeft ρ.η

end ArtinAllFields.GammaSpaceModel
