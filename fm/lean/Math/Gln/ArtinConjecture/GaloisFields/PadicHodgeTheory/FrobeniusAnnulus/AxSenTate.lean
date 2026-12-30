import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Gap
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle
namespace ArtinGalois.CyclotomicTiltDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Eps178 : Prop := ∀ G' : Subgroup (Γ p), G'.Normal → IsOpen (G' : Set (Γ p)) → ∀ m₀ : ℕ,
  ∃ (m : ℕ) (γ : Γ p), m₀ ≤ m ∧ 2 ≤ m ∧ γ ∈ G' ∧ EpsNear m γ ∧ ¬ EpsNear (m + 1) γ

def Theta178 : Prop := ∀ (γ : Γ p) (m c : ℕ), 2 ≤ m → m < c → EpsNear m γ → ¬ EpsNear (m + 1) γ →
  (∀ k : ℕ, 1 ≤ k → ¬ p ^ m ∣ k → ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose k : ℕ) : ZMod p) = 0) ∧
    ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose (p ^ m) : ℕ) : ZMod p) ≠ 0

def AxSenTateTiltIntegral : Prop := ∀ z : Fl p, IsZeta z → ∀ x ∈ OE (p := p), ∃ v v', InV z v ∧ MemFractionalPowerSpan z v' ∧ x = v + v'

def Fin178 : Prop := ∀ z : Fl p, IsZeta z → ∀ G' : Subgroup (Γ p), G'.Normal → IsOpen (G' : Set (Γ p)) →
  ∃ (n : ℕ) (b : Fin n → Fl p) (d : Fl p), d ≠ 0 ∧ d ∈ OE (p := p) ∧ (∀ i, b i ∈ OE' G') ∧
    (∀ x ∈ OE' G', ∃ a : Fin n → Fl p, (∀ i, a i ∈ OE (p := p)) ∧ d * x = ∑ i, a i * b i) ∧
    ∀ᶠ γ in 𝓝 (1 : Γ p), γ ∈ G' → ∃ A : Matrix (Fin n) (Fin n) (Fl p), (∀ i j, A i j ∈ OE (p := p)) ∧
      (∀ i, σF γ (b i) = ∑ j, A i j * b j) ∧ ∀ i j, piT z ∣ A i j - if i = j then 1 else 0

def GammaSubOneOfAxSenTate : Prop := (∀ (q : ℕ) [Fact q.Prime], @AxSenTateTiltIntegral q _) → ∀ (q : ℕ) [Fact q.Prime], @GammaSubOneOrderAndInverse q _

def Gap178k : Prop := (∀ (q : ℕ) [Fact q.Prime], @GammaSubOneOrderAndInverse q _ ∧ @Eps178 q _ ∧ @Theta178 q _ ∧ @AxSenTateTiltIntegral q _ ∧
  @Fin178 q _) → ∀ (q : ℕ) [Fact q.Prime], @Gap178 q _
end
end ArtinGalois.CyclotomicTiltDescent
namespace ArtinGalois.PadicHodgeTateDualityStatements
def Eps178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.Eps178 q _
def Theta178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.Theta178 q _
def AxSenTateTiltAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.AxSenTateTiltIntegral q _
def Fin178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.Fin178 q _
end ArtinGalois.PadicHodgeTateDualityStatements
