import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.OneCuspDefs

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0
open AbsoluteGrothendieck.L0 (Eqv)
variable (p : ℕ) [Fact p.Prime]

def One_Cut : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (x : z.G.CC) (g : ℕ) (α β : Fin g → M.up.V)
    (y : Fin 1 → M.up.V), IsMarkedOneCuspModule M g α β y → z.Cl x → z.eta x = 0 → ¬ Eqv z.β 0 x →
    z.m x ≤ 2 * z.ky x ∧ ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → 2 * z.jk k x < z.m x

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
