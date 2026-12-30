import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.W82
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def NormStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (c : Fin X.n) (t : X.F) (T : Pre A) (O : Place (Qb p) T.KK),
    2 ≤ X.n → IsCuspidalPlaceAtAllLevels T.toPre0 O (Cyc (t * X.x c * t⁻¹)) → ∀ e : T.E, Fix T.toPre0 O e →
    ∀ a ∈ Cyc (t * X.x c * t⁻¹), W77.cj (e : ArithSemidirectProduct₂ A) a ∈ Cyc (t * X.x c * t⁻¹)

def CuspidalPlaceLimitOfZeros : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 c : Fin X.n) (t : X.F) (N : Subgroup X.F), 2 ≤ X.n →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0) → IsOpen (N : Set X.F) →
    ∃ (M : Mod X) (n : ℕ) (G : GaussField₂ p n) (E : ℕ → Fin M.h → Fin n → G.CC), M.IsFull ∧ M.V ≤ N ∧
      ∀ T : Pre A, Two T.toPre0 N → ∀ O : Place (Qb p) T.KK, IsCuspidalPlaceAtAllLevels T.toPre0 O (Cyc (t * X.x c * t⁻¹)) →
        ∃ (io : ℕ → (T.KK →+* G.CC)) (q : ℕ → G.De → X.F),
          (∀ᶠ i in (hyperfilter ℕ : Filter ℕ), IsPt T.toPre0 M.V G (io i) (q i) ∧
            G.hy (fun δ => M.ab (q i δ)) = E i) ∧ TendsToPlace (hyperfilter ℕ) (fun i => io i) O

end
end AbsoluteGrothendieck.W82
