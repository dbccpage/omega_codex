import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace CuspLoopStars

def SquareCommutes : Prop := ∀ (X : Type) [TopologicalSpace X] (F : C(unitInterval × unitInterval, X))
  (p : Path (F (0, 0)) (F (1, 0))) (q : Path (F (1, 0)) (F (1, 1)))
  (l : Path (F (0, 0)) (F (0, 1))) (t : Path (F (0, 1)) (F (1, 1))),
  (∀ s, p s = F (s, 0)) → (∀ s, q s = F (1, s)) → (∀ s, l s = F (0, s)) → (∀ s, t s = F (s, 1)) →
  cls q * cls p = cls t * cls l

def STc (I : Type) : Prop :=
  ∃ (ρ : PlaneConfiguration I) (x : PuncturedLine ρ) (ℓ : I → G (PuncturedLine ρ)) (T : I → G (M (Option I))),
    (∀ i, IsCuspLoop ρ i x (ℓ i)) ∧ (∀ w, IsClusterTwist {some w}ᶜ (inc ρ x) (T w)) ∧
    (∀ i w, i ≠ w → Commute (profinitePathMap (inc ρ) (ℓ i)) (T w)) ∧
    ∀ p : Path x x, cls p ∈ Subgroup.closure (Set.range ℓ)

def STg : Prop := TowerInjectivity.GenerationByOpenCover → TowerInjectivity.PuncturedConvexSetLoops → SquareCommutes → ∀ (I : Type) [Finite I], 3 ≤ Nat.card I → STc I

def STm : Prop := Base → (∀ (I : Type) [Finite I], 3 ≤ Nat.card I → STc I) → TowerInjectivity.ST

theorem hs_of (hg : STg) (hm : STm) (hs : SquareCommutes) : TowerInjectivity.HS :=
  fun hB hGC hCY => hm hB (hg hGC hCY hs)

end CuspLoopStars
end PadicSections.GrothendieckTeichmullerTheory
