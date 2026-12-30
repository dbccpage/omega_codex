import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def transferDualClassUnitMul : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → ∀ (U U' : Subgroup F), U' ≤ U → IsOpen (U' : Set F) →
    ∀ (g g' : ℕ) (a b : Fin g → U) (a' b' : Fin g' → U'), SurfSys p U g a b →
      SurfSys p U' g' a' b' → ∀ z ∈ U', ∀ ℓ ℓ' : F → ℤ_[p], IsHom p U ℓ → IsHom p U' ℓ' →
      (∀ L, IsHom p U L → om p a b ℓ L = L z) → (∀ L, IsHom p U' L → om p a' b' ℓ' L = L z) →
      ∃ s : ZMod p, s ≠ 0 ∧ ∀ [(U'.subgroupOf U).FiniteIndex]
        (ϕ : U'.subgroupOf U →* Multiplicative (ZMod p)),
        (∀ x : U'.subgroupOf U, Multiplicative.toAdd (ϕ x) = PadicInt.toZMod (ℓ' ((x : U) : F))) →
        ∀ h : U, Multiplicative.toAdd (ϕ.transfer h) = s * PadicInt.toZMod (ℓ h)

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
