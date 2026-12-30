import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.Statement

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (l : ℕ) [Fact l.Prime]

def SurfaceGroupExample : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
    (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
    (a b : Fin g → (⊤ : Subgroup G)), ProP l G ∧ SurfSys l ⊤ g a b ∧ ¬ IsProcyclicSubgroup (Der G) ∧
      ∀ U : Subgroup G, IsOpen (U : Set G) →
        ∃ M C : Subgroup G, Cen l (MulAut.conj : G →* MulAut G) (fun _ : Unit => Der G) U M C

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
