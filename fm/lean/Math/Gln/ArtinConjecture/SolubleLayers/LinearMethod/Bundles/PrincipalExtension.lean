import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SliceExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ExistenceOfSolutions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Residual.LeadingFormTower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.KidaCongruence
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Function
open Rep (BoundaryRing boundaryRingReduction)

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X₀ X : R.Slice D.toR} [X.Principal]

theorem imports {M : SliceTheory.Meas X₀} (hM : M.Layers) (E : X₀.Ext X) (inj : Injective E.f) (hl : hM.tower.Liftable) (ha : hM.tower.Analytic)
    (G : ∀ b, Tr.Gal (M.map E) b) : Imports (X := X) ((hM.map E inj).tower.F ⊥) := by
  obtain ⟨N, h⟩ := Tower.solved (X := X₀.toSliceRing) hM.tower hl ha
  have (K : Type) [Field K] [IsAlgClosed K] (j : (⊥ : Lev D).edge.𝔸 X.Λ →+* K) (hj : Injective j) :=
    hM.map_solved E inj j (h (j := j.comp (Edge.spec _ E.f)) (hj.comp (SliceExtension.spec_inj E.f _ inj)))
  exact Tr.imports (hM.map E inj) G ⟨N, fun K _ _ j hj => (this K j hj).imp fun _ => .imp fun _ => .imp id fun h L Q => h L Q trivial⟩

end ArtinSoluble.L.LagrangianBundles
