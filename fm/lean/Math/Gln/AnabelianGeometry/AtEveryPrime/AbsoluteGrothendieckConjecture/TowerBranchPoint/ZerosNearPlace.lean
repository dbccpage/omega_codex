import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Defs

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ZerosTendToPlaceWithExponents₂AtEveryPrime {n : ℕ} (J : Set (Fin n)) (e : ℕ → Fin n → ℕ) (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (V : Subgroup X.F) (G : GaussField₂ p n) (g : Fin n → T.KK)
    (O : Place (Qb p) T.KK), IsOpen (V : Set X.F) → (∀ j, g j ∈ T.M V) → (∃ j ∈ J, g j ≠ 0) →
    (∃ l, ∀ j ∈ J, O.1.valuation (g j) < O.1.valuation (g l)) →
    ∃ io : ℕ → (T.KK →+* G.CC), (∀ N, IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime G (io N)) ∧ TendsToPlace 𝒰 (fun N => io N) O ∧
      ∀ᶠ N in (𝒰 : Filter ℕ), ∑ j, G.θ j * io N ((p : T.KK) ^ e N j * g j) = 0

end

end AbsoluteGrothendieck.W82
