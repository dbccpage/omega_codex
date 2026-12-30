import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.AxSenTate
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle
namespace ArtinGalois.CyclotomicTiltDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def GammaSubOneRaisesOrder : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p → ∀ (γ : Γ p) (m : ℕ), 2 ≤ m → EpsNear m γ → ¬ EpsNear (m + 1) γ →
  ∀ (x : Fl p) (k : ℕ), InV z x → piT z ^ k ∣ x → piT z ^ (k + p ^ m - 1) ∣ σF γ x - x
def GammaSubOneInjective : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p → ∀ (γ : Γ p) (m : ℕ), 2 ≤ m → EpsNear m γ → ¬ EpsNear (m + 1) γ →
  ∀ y, MemFractionalPowerSpan z y → σF γ y = y → y = 0
def GammaSubOneBoundedInverse : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p → ∀ (γ : Γ p) (m : ℕ), 2 ≤ m → EpsNear m γ → ¬ EpsNear (m + 1) γ →
  ∀ (x : Fl p) (k : ℕ), MemFractionalPowerSpan z x → piT z ^ (k + p ^ (m - 1)) ∣ x → ∃ y, MemFractionalPowerSpan z y ∧ σF γ y - y = x ∧ piT z ^ k ∣ y
def GammaSubOneOfParts : Prop := (∀ (q : ℕ) [Fact q.Prime], @GammaSubOneRaisesOrder q _ ∧ @GammaSubOneInjective q _ ∧ @GammaSubOneBoundedInverse q _) →
  ∀ (q : ℕ) [Fact q.Prime], @GammaSubOneOrderAndInverse q _
end
end ArtinGalois.CyclotomicTiltDescent
namespace ArtinGalois.PadicHodgeTateDualityStatements
def GammaSubOneRaisesOrderAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.GammaSubOneRaisesOrder q _
def GammaSubOneInjectiveAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.GammaSubOneInjective q _
def GammaSubOneBoundedInverseAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.GammaSubOneBoundedInverse q _
end ArtinGalois.PadicHodgeTateDualityStatements
