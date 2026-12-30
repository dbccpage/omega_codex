import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedModelStatement

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (p : ℕ) [Fact p.Prime] (k k' G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
def Big : Prop := ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ (g n : ℕ) (α β : Fin g → U) (x : Fin n → U), CurveSurfaceGroup.Pre p α β x ∧ U.index + 2 ≤ 2 * g + n
def ProPNormalSubgroupProperty : Prop := p ≠ 2 → ProP p G → Big p G → ∀ (D N : Subgroup G) (s : Finset G), IsOpen (D : Set G) → N ≤ D →
  (∀ d ∈ D, ∀ y ∈ N, d * y * d⁻¹ ∈ N) → N = (Subgroup.closure (s : Set G)).topologicalClosure → N = ⊥ ∨ IsOpen (N : Set G)
def LevelGenusAndFiniteGeneration : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C (h : Ge L →* G),
  Cv L C → IsStableUnramifiedProPQuotient L C p h → ProP p G ∧ (∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤) ∧
  (Nonempty (algebraicClosure K Ω →+* PadicAlgCl p) → h.ker = MaxProPUnramifiedKernel L C p → (∃ x y : G, x * y ≠ y * x) → Big p G ∧ Infinite G)
def PlaceStabilizersUnchanged : Prop := ∀ (ι : k →+* k') (T : BranchedGaloisCover k G) (U : BranchedGaloisCover k' G) J, T.Ext ι U J → Cof p T → Cof p U
def InertiaLiftsToGaussRing : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) (A : Finset Ω),
  Cv L ∅ → (A : Set Ω) ⊆ L → ∃ A1 : Finset K, ∀ W : ValuationSubring (algebraicClosure K Ω), (∀ c ∈ A1, algebraMap K _ c ∈ W) →
    ∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, (∀ x ∈ W, W.valuation (σ x - x) < 1) →
      ∃ (V : ValuationSubring Ω) (s : Ω ≃ₐ[L] Ω), V.comap (algebraMap _ Ω) = W ∧ (A : Set Ω) ⊆ V ∧
        (∀ x ∈ V, V.valuation (s x - x) < 1) ∧ ∀ c : algebraicClosure K Ω, s (c : Ω) = (σ c : Ω)
end ProPGrothendieck
