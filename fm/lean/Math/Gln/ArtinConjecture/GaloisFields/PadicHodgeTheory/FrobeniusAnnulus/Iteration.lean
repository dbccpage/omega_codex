import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.SeriesBounds
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle
namespace ArtinGalois.CyclotomicTiltDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def rX (p : ℕ) (n : ℤ) : ℕ := ((-n) % (p : ℤ)).toNat

def ScaledCoefficientMem (z : Fl p) (n : ℤ) (v : Fl p) : Prop := InV z (v * varpi z ^ rX p n)

def XV' (z : Fl p) (n : ℤ) (v : Fl p) : Prop := MemFractionalPowerSpan z (v * varpi z ^ rX p n)

def IsScaledCoefficientSeries (z : Fl p) (F : ℤ → Fl p) : Prop := IsFixedFieldSeries z F ∧ ∀ n, ScaledCoefficientMem z n (F n)

def IsFractionalCoefficientSeries (z : Fl p) (F : ℤ → Fl p) : Prop := IsFixedFieldSeries z F ∧ ∀ n, XV' z n (F n)

def VarpiPowDvdCoeff (z : Fl p) (k : ℕ) (F : ℤ → Fl p) : Prop := ∀ n, varpi z ^ k ∣ F n

def SplitS : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p →
  (∀ F, IsFixedFieldSeries z F → ∃ FV FV', IsScaledCoefficientSeries z FV ∧ IsFractionalCoefficientSeries z FV' ∧ F = FV + FV') ∧
  (∀ F G, IsScaledCoefficientSeries z F → IsScaledCoefficientSeries z G → IsScaledCoefficientSeries z (F + G) ∧ IsScaledCoefficientSeries z (F - G)) ∧
  (∀ F G, IsFractionalCoefficientSeries z F → IsFractionalCoefficientSeries z G → IsFractionalCoefficientSeries z (F + G) ∧ IsFractionalCoefficientSeries z (F - G)) ∧
  (∀ (g : Γ p) F, IsScaledCoefficientSeries z F → IsScaledCoefficientSeries z (completedCircleAction z g F)) ∧ (∀ (g : Γ p) F, IsFractionalCoefficientSeries z F → IsFractionalCoefficientSeries z (completedCircleAction z g F)) ∧
  (∀ (k : ℕ) F, IsScaledCoefficientSeries z F → IsScaledCoefficientSeries z (completedCircleMulXPow z k F)) ∧ (∀ (k : ℕ) F, IsFractionalCoefficientSeries z F → IsFractionalCoefficientSeries z (completedCircleMulXPow z k F)) ∧
  (∀ (j : ℕ) F, IsScaledCoefficientSeries z F → IsScaledCoefficientSeries z ((j : Fl p) • F)) ∧ (∀ (j : ℕ) F, IsFractionalCoefficientSeries z F → IsFractionalCoefficientSeries z ((j : Fl p) • F)) ∧
  (∀ (k : ℕ) F, IsScaledCoefficientSeries z F → VarpiPowDvdCoeff z k F → ∃ G, IsScaledCoefficientSeries z G ∧ completedCircleMulXPow z k G = F)

def GammaSubOneOrderStep : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p → ∀ (γ : Γ p) (m : ℕ), 2 ≤ m → EpsNear m γ → ¬ EpsNear (m + 1) γ →
  (∀ (G : ℤ → Fl p) (k : ℕ), IsScaledCoefficientSeries z G → VarpiPowDvdCoeff z k G → VarpiPowDvdCoeff z (k + p ^ m + 3) (completedCircleAction z γ G - G)) ∧
  (∀ H, IsFractionalCoefficientSeries z H → ∃ G, IsFractionalCoefficientSeries z G ∧ ∀ k : ℕ, VarpiPowDvdCoeff z (k + 2 * p ^ (m - 1) + 2) H →
      VarpiPowDvdCoeff z k G ∧ VarpiPowDvdCoeff z (k + 2 * p ^ (m - 1) + p ^ m - 1) (completedCircleAction z γ G - G - H)) ∧
  (∀ (G : ℤ → Fl p) (k : ℕ), IsFractionalCoefficientSeries z G → VarpiPowDvdCoeff z (k + 2 * p ^ (m - 1) + 2) (completedCircleAction z γ G - G) → VarpiPowDvdCoeff z k G) ∧
  (∀ (FV FV' : ℤ → Fl p) (k : ℕ), IsScaledCoefficientSeries z FV → IsFractionalCoefficientSeries z FV' → VarpiPowDvdCoeff z (k + 2) (FV + FV') → VarpiPowDvdCoeff z k FV ∧ VarpiPowDvdCoeff z k FV')

def Split178 : Prop := (∀ (q : ℕ) [Fact q.Prime], @AxSenTateSplitDivisibility q _ ∧ @Stab178 q _) → ∀ (q : ℕ) [Fact q.Prime], @SplitS q _

def Step178 : Prop := (∀ (q : ℕ) [Fact q.Prime], @GammaSubOneOrderAndInverse q _ ∧ @AxSenTateSplitDivisibility q _ ∧ @Stab178 q _) →
  ∀ (q : ℕ) [Fact q.Prime], @GammaSubOneOrderStep q _

def Iter178 : Prop := (∀ (q : ℕ) [Fact q.Prime], @SplitS q _ ∧ @GammaSubOneOrderStep q _ ∧ @Theta178 q _) →
  ∀ (q : ℕ) [Fact q.Prime], @TwistedGammaSubOneBound q _

end
end ArtinGalois.CyclotomicTiltDescent
