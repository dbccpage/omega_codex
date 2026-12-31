import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.GroupStatements

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
def RootsAreHomomorphisms : Prop := ForallGroupMultiplierLayer fun p _ Y G _ _ _ U => ∀ D ≤ G, ∀ B, IsSaturatedLatticePreimage U B → B ≠ U → (∀ k ∈ D, Kb U k B ∧ ∃ N, IsUnipotentLogarithm U k N) → ∃ (r n : ℕ) (c : D → Fin r → U), n ≠ 0 ∧ ∀ k, SO.U.HasRootsOnCharacters U k.1 B (c k) ∧ (∀ k' i, ((c k i * c k' i)⁻¹ * c (k * k') i).1 ∈ B) ∧
  (∀ B', B ≤ B' → IsSaturatedLatticePreimage U B' → ((∀ i, (c k i).1 ∈ B') ↔ ∀ ψ : U →* ℂ_[p], Continuous ψ → B'.subgroupOf U ≤ ψ.ker → VirtuallySolubleAction.IsUnipotentOnCocycles (.zpowers k.1) ψ)) ∧
  ∀ σ ∈ Subgroup.normalizer (D : Set (MulAut Y.Q)), Continuous σ → (∀ y, σ y ∈ B ↔ y ∈ B) → ∀ (k' : D) i, k' = σ ^ n * k * (σ ^ n)⁻¹ → ((σ ^ n) (c k i))⁻¹ * c k' i ∈ B
def PadicPowersOfAutomorphisms : Prop := ForallSurfaceGroups fun p _ Y => ∀ G : Subgroup (MulAut Y.Q), IsCompactOverInner G → ∀ k : G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k.1 → ∃ τ : Multiplicative ℤ_[p] →* G, τ (.ofAdd 1) = k ∧ Continuous fun z : _ × Y.Q => (τ z.1).1 z.2
def RootHomomorphismImplications : Prop := (F.T0 → SO.U.UnipotentRoots → RootsAreHomomorphisms) ∧ PadicPowersOfAutomorphisms ∧ (K1 → RootsAreHomomorphisms → PadicPowersOfAutomorphisms → LastStepWeightPlanes)
end ProPGrothendieck.SO.A.U
