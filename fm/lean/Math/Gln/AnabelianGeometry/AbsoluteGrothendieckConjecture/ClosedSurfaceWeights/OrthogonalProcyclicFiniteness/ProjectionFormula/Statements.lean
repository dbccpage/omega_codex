import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open scoped Classical in
def homCorestriction {F : Type} [Group F] (U W : Subgroup F) (m : F → ℤ_[p]) (x : F) : ℤ_[p] :=
  if hx : x ∈ U then
    ∑ᶠ q : U ⧸ W.subgroupOf U, m ((q.out⁻¹ * ⟨x, hx⟩ * ((⟨x, hx⟩ : U)⁻¹ • q).out : U) : F)
  else 0

def corestrictionIsContinuousHom : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U W : Subgroup F), IsOpen (U : Set F) → IsOpen (W : Set F) → W ≤ U →
    ∀ m, IsHom p W m → IsHom p U (homCorestriction p U W m)

def corestrictionTransitive : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U V W : Subgroup F), IsOpen (U : Set F) → IsOpen (V : Set F) →
    IsOpen (W : Set F) → W ≤ V → V ≤ U → ∀ m, IsHom p W m →
      ∀ x ∈ U, homCorestriction p U V (homCorestriction p V W m) x = homCorestriction p U W m x

def surfaceFormNondegenerate : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U : Subgroup F) (g : ℕ) (a b : Fin g → U), SurfSys p U g a b →
    ∀ l, IsHom p U l → (∀ l', IsHom p U l' → om p a b l l' = 0) → ∀ x ∈ U, l x = 0

def intersectionProjectionFormula : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → ∀ (U W : Subgroup F), IsOpen (U : Set F) →
    IsOpen (W : Set F) → W ≤ U → ∀ (g g' : ℕ) (a b : Fin g → U) (a' b' : Fin g' → W),
      SurfSys p U g a b → SurfSys p W g' a' b' →
      ∃ ε : ℤ_[p]ˣ, ∀ l m, IsHom p U l → IsHom p W m →
        om p a' b' l m = (ε : ℤ_[p]) * om p a b l (homCorestriction p U W m)

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
