import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MetabelianJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
section
variable (p : ℕ) [Fact p.Prime]
def IsContinuousActionFixing {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (Qb p) Q) {G1 : Subgroup (padicAbsGaloisGroup p)} (ρ1 : G1 →* MulAut Q)
    (r : G1 →* RingAut T.KK) (B : Finset T.KK) : Prop := (∀ σ : G1, T.LiesOverWithActionFixing (σ : padicAbsGaloisGroup p) (r σ) (ρ1 σ) B) ∧
  ∀ z, ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → r σ z = z
def PadicInertiaDescription : Prop := (∀ σ : padicAbsGaloisGroup p, σ ∈ padicInertiaSubgroup p ↔ ∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1) ∧
  ∀ c : Finset (Qb p), ∃ σ ∈ padicInertiaSubgroup p, (∀ x ∈ c, σ x = x) ∧ padicCyclotomicChar σ ≠ 1
end
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
def SurfaceTowerSectionProperty : Prop := IsOddProPSurfaceGroup p a b → ∀ (T : BranchedGaloisCover (Qb p) Q) (B : Finset T.KK) (G2 : Subgroup (padicAbsGaloisGroup p)), T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) → IsOpen (G2 : Set (padicAbsGaloisGroup p)) →
  ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut Q) (ρ : H0 →* MulAut Q) (r : G1 →* RingAut T.KK),
    G1 ≤ G2 ∧ CurveSurfaceGroup.Act p ρ1 ρ ∧ IsContinuousActionFixing p T ρ1 r B ∧ GalHypS p H0 Q ρ ∧ OnlyWeightsZeroOne p ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ
def CyclotomicActionOnSurfaceTower : Prop := IsOddProPSurfaceGroup p a b → ∀ T : BranchedGaloisCover (Qb p) Q, T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) → T.Mvd p a b (RingHom.id _) →
  ∃ B, ∀ σ ∈ padicInertiaSubgroup p, ∀ τ κ, T.LiesOverWithActionFixing σ τ κ B → ActsOnSecondHomologyBy p a b κ (padicCyclotomicChar σ : ℤ_[p]ˣ)
def SurfaceTowerSolutionStable : Prop := IsOddProPSurfaceGroup p a b → ∀ (T : BranchedGaloisCover (Qb p) Q) K1, T.Sol g K1 → T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) ∧
  ∃ B, ∀ (σ : padicAbsGaloisGroup p) τ κ, T.LiesOverWithActionFixing σ τ κ B → (∀ z, τ z ∈ K1 ↔ z ∈ K1) ∧ ActsOnSecondHomologyBy p a b κ (padicCyclotomicChar σ : ℤ_[p]ˣ)
def PadicSurfaceTowerHasSolution : Prop := IsOddProPSurfaceGroup p a b → ∀ T : BranchedGaloisCover (Qb p) Q, T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) → T.Mvd p a b (RingHom.id _) → ∃ K1, T.Sol g K1
def SurfaceTowerSolutionUnique : Prop := IsOddProPSurfaceGroup p a b → Nonempty (k →+* Qb p) → ∀ (T : BranchedGaloisCover k Q) K1 K2, T.Sol g K1 → T.Sol g K2 → K1 = K2
def SurfaceTowerUniqueMorphism : Prop := IsOddProPSurfaceGroup p a b → ∀ T T' : BranchedGaloisCover (Qb p) Q, T.IsFreeOnPlacesWithGenus g → T'.IsFreeOnPlacesWithGenus g → T.SmallAutomorphismsLiftToTowers p T' ℚ_[p] (Tr p) → ∃! θ, T.Mor T' θ
end ProPGrothendieck
