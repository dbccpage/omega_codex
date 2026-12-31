import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)

def CurveSkeleton : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (Γ : Subgroup (LocalGalois q)) (E F G : Type)
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (ι : F →* E) (r : E →* Γ) (f : E →* G) (π : G →* LocalGalois q)
    (g n : ℕ) (x : Fin n → F), g + 1 < q → 2 < 2 * g + n → IsOpen (Γ : Set (LocalGalois q)) →
    Continuous r → Function.Surjective r → Continuous ι → Function.Injective ι → ι.range = r.ker →
    AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsQuotE q ι r x g True → Continuous f → Continuous π → (∀ e, π (f e) = r e) →
    IsPrimeTo q (r.ker.map f) →
    ∃ C : Fin n → Subgroup E, (∀ i, IsClosed (C i : Set E) ∧ C i ⊓ r.ker = Cyc (ι (x i))) ∧
      Nonempty (Skeleton π (r.ker.map f) (fun i => (C i).map f) (2 * g + n - 2))

def NodalSkeleton : Prop :=
  ∀ (q : ℕ) [Fact q.Prime] (Γ : Subgroup (LocalGalois q)) (E G : Type)
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (r : E →* Γ) (f : E →* G) (π : G →* LocalGalois q) (g n k : ℕ)
    (α β : Fin g → r.ker) (x : Fin n → r.ker) (𝒢 : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups r.ker k n), g + 2 < q → 2 < 2 * g + n →
    IsOpen (Γ : Set (LocalGalois q)) → Continuous r → Function.Surjective r → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll α β x →
    AbsoluteGrothendieck.ProfiniteNodalTheorem.Nod q r x g 𝒢 → Continuous f → Continuous π → (∀ e, π (f e) = r e) →
    IsPrimeTo q (r.ker.map f) →
    ∃ (C : Fin n → Subgroup G) (S : Skeleton π (r.ker.map f) C (2 * g + n - 2)),
      (∀ i, C i ⊓ π.ker = Cyc (f (x i))) ∧ S.IsStable ∧ (0 < k → Nonempty S.E)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
