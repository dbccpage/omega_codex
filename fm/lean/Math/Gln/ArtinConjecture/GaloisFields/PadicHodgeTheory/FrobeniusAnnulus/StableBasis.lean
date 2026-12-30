import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.AxSenTateParts
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle
namespace ArtinGalois.CyclotomicTiltDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def AxSenTateSplitDivisibility : Prop := ∀ z : Fl p, IsZeta z → ∀ x ∈ OE (p := p), ∀ k : ℕ, piT z ^ k ∣ x →
  ∃ v v', InV z v ∧ MemFractionalPowerSpan z v' ∧ x = v + v' ∧ piT z ^ k ∣ v ∧ piT z ^ k ∣ v'

def Stab178 : Prop := ∀ z : Fl p, IsZeta z → ∀ (g : Γ p) (x : Fl p),
  (InV z x → InV z (σF g x)) ∧ (MemFractionalPowerSpan z x → MemFractionalPowerSpan z (σF g x))

def Fin178b : Prop := ∀ z : Fl p, IsZeta z → ∀ G' : Subgroup (Γ p), G'.Normal → IsOpen (G' : Set (Γ p)) →
  ∃ (n : ℕ) (b : Fin n → Fl p) (d : Fl p) (U : Subgroup (Γ p)), d ≠ 0 ∧ d ∈ OE (p := p) ∧ (∀ i, b i ∈ OE' G') ∧
    (∀ a : Fin n → Fl p, (∀ i, a i ∈ OE (p := p)) → ∑ i, a i * b i = 0 → ∀ i, a i = 0) ∧
    (∀ x ∈ OE' G', ∃ a : Fin n → Fl p, (∀ i, a i ∈ OE (p := p)) ∧ d * x = ∑ i, a i * b i) ∧
    U ≤ G' ∧ U.Normal ∧ IsOpen (U : Set (Γ p)) ∧
    ∀ γ ∈ U, ∃ A : Matrix (Fin n) (Fin n) (Fl p), (∀ i j, A i j ∈ OE (p := p)) ∧
      (∀ i, σF γ (b i) = ∑ j, A i j * b j) ∧ ∀ i j, piT z ∣ A i j - if i = j then 1 else 0

def Gap178k2 : Prop := (∀ (q : ℕ) [Fact q.Prime], @GammaSubOneOrderAndInverse q _ ∧ @Eps178 q _ ∧ @Theta178 q _ ∧ @AxSenTateSplitDivisibility q _ ∧
  @Stab178 q _ ∧ @Fin178b q _) → ∀ (q : ℕ) [Fact q.Prime], @Gap178 q _
end
end ArtinGalois.CyclotomicTiltDescent
namespace ArtinGalois.PadicHodgeTateDualityStatements
def AxSenTateSplitDivisibilityAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.AxSenTateSplitDivisibility q _
def Stab178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.Stab178 q _
def Fin178bC : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.Fin178b q _
end ArtinGalois.PadicHodgeTateDualityStatements
