import Gln.ArtinConjecture.AllFields.GammaSpaces.Straightening.Straighten
import Gln.ArtinConjecture.AllFields.GammaSpaces.Straightening.SuspensionShift
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] {I J : Type} [SmallCategory I] [SmallCategory J]
  {Γ Λ : Type} [Group Γ] [CommGroup Λ]

variable (p κ I) in
theorem isShift_susp (N : ℕ) : IsShift p κ N ((Functor.const I).obj (susp N)) := SphereStraightening.isShift_susp N

theorem Linked.straighten {S : Type} [Finite S] {k : ℕ} {X Y : KSp κ (SingleObj (Mid S (step p k)))}
    (h : Linked p (fun _ : Unit => cyc (Mid.c S (step p k))) X Y) :
    ∃ (N : ℕ) (Φ : SingleObj (Multiplicative (ZMod (p ^ (k + 1)))) ⥤ GSp ⥤ GSp), IsShift p κ N Φ ∧
      ∃ (Z : KSp κ _) (f : X ⟶ Z) (s : (kap κ (SemidirectProduct.rightHom.toFunctor ⋙ Φ)).obj Y ⟶ Z), stableHomologyEquivalences p _ s ∧
        ConeFiniteProjDim (Functor.whiskerLeft (cyc (Mid.c S (step p k))) ((diagramTwistedChains (Units.coeHom κ) _).map f)) := SphereStraightening.straighten h

end ArtinAllFields.GammaSpaceModel
