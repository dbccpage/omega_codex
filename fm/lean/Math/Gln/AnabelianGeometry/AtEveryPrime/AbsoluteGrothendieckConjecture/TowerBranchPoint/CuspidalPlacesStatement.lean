import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspidalPlacesStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NormStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c : Fin X.n) (t : X.F) (T : PreAtEveryPrime A) (O : Place (Qb p) T.KK),
    2 ≤ X.n → IsCuspidalPlaceAtAllLevelsAtEveryPrime T.toPre0AtEveryPrime O (Cyc (t * X.x c * t⁻¹)) → ∀ e : T.E, FixAtEveryPrime T.toPre0AtEveryPrime O e →
    ∀ a ∈ Cyc (t * X.x c * t⁻¹), W77.cjAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) a ∈ Cyc (t * X.x c * t⁻¹)

def CuspidalPlaceLimitOfZerosAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F) (N : Subgroup X.F), 2 ≤ X.n →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → IsOpen (N : Set X.F) →
    ∃ (M : ModAtEveryPrime X) (n : ℕ) (G : GaussField₂ p n) (E : ℕ → Fin M.h → Fin n → G.CC), M.IsFull ∧ M.V ≤ N ∧
      ∀ T : PreAtEveryPrime A, TwoAtEveryPrime T.toPre0AtEveryPrime N → ∀ O : Place (Qb p) T.KK, IsCuspidalPlaceAtAllLevelsAtEveryPrime T.toPre0AtEveryPrime O (Cyc (t * X.x c * t⁻¹)) →
        ∃ (io : ℕ → (T.KK →+* G.CC)) (q : ℕ → G.De → X.F),
          (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G (io i) (q i) ∧
            G.hy (fun δ => M.ab (q i δ)) = E i) ∧ TendsToPlace (hyperfilter ℕ) (fun i => io i) O

end

end AbsoluteGrothendieck.W82
