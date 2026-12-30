import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Iteration
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle
namespace ArtinGalois.CyclotomicTiltDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def SplitS2 : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p →
  (∀ F, IsFixedFieldSeries z F → ∃ FV FV', IsScaledCoefficientSeries z FV ∧ IsFractionalCoefficientSeries z FV' ∧ completedCircleMulXPow z 1 F = FV + FV') ∧
  (∀ F G, IsScaledCoefficientSeries z F → IsScaledCoefficientSeries z G → IsScaledCoefficientSeries z (F + G) ∧ IsScaledCoefficientSeries z (F - G)) ∧
  (∀ F G, IsFractionalCoefficientSeries z F → IsFractionalCoefficientSeries z G → IsFractionalCoefficientSeries z (F + G) ∧ IsFractionalCoefficientSeries z (F - G)) ∧
  (∀ (g : Γ p) F, IsScaledCoefficientSeries z F → IsScaledCoefficientSeries z (completedCircleAction z g F)) ∧ (∀ (g : Γ p) F, IsFractionalCoefficientSeries z F → IsFractionalCoefficientSeries z (completedCircleAction z g F)) ∧
  (∀ (k : ℕ) F, IsScaledCoefficientSeries z F → IsScaledCoefficientSeries z (completedCircleMulXPow z k F)) ∧ (∀ (k : ℕ) F, IsFractionalCoefficientSeries z F → IsFractionalCoefficientSeries z (completedCircleMulXPow z k F)) ∧
  (∀ (j : ℕ) F, IsScaledCoefficientSeries z F → IsScaledCoefficientSeries z ((j : Fl p) • F)) ∧ (∀ (j : ℕ) F, IsFractionalCoefficientSeries z F → IsFractionalCoefficientSeries z ((j : Fl p) • F)) ∧
  (∀ (k : ℕ) F, IsScaledCoefficientSeries z F → VarpiPowDvdCoeff z k F → ∃ G, IsScaledCoefficientSeries z G ∧ completedCircleMulXPow z k G = F)

def Split178b : Prop := (∀ (q : ℕ) [Fact q.Prime], @AxSenTateSplitDivisibility q _ ∧ @Stab178 q _) → ∀ (q : ℕ) [Fact q.Prime], @SplitS2 q _
def Iter178b : Prop := (∀ (q : ℕ) [Fact q.Prime], @SplitS2 q _ ∧ @GammaSubOneOrderStep q _ ∧ @Theta178 q _) →
  ∀ (q : ℕ) [Fact q.Prime], @TwistedGammaSubOneBound q _
end
end ArtinGalois.CyclotomicTiltDescent
