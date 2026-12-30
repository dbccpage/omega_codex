import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.StableBasis
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle
namespace ArtinGalois.CyclotomicTiltDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def IsFixedFieldSeries (z : Fl p) (F : ℤ → Fl p) : Prop := IsHat z F ∧ ∀ n : ℤ, F n ∈ OE (p := p)

def DeltaB (z : Fl p) (c : ℕ) (γ : Γ p) {n : ℕ} (B : Matrix (Fin n) (Fin n) (Fl p)) (F : Fin n → ℤ → Fl p)
    (j : Fin n) : ℤ → Fl p :=
  (∑ i, B i j • twistedTruncatedAction z c γ (F i)) - F j

def BoundB (z : Fl p) (γ : Γ p) {n : ℕ} (B : Matrix (Fin n) (Fin n) (Fl p)) (a c : ℕ) : Prop :=
  (∀ F : Fin n → ℤ → Fl p, (∀ i, IsFixedFieldSeries z (F i)) → (∀ j, CongrModVarpiPow z c (DeltaB z c γ B F j) 0) →
      ∀ j, CongrModVarpiPow z c (completedCircleMulXPow z a (F j)) 0) ∧
    ∀ F : Fin n → ℤ → Fl p, (∀ i, IsFixedFieldSeries z (F i)) →
      ∃ G : Fin n → ℤ → Fl p, (∀ i, IsFixedFieldSeries z (G i)) ∧ ∀ j, CongrModVarpiPow z c (completedCircleMulXPow z a (F j)) (DeltaB z c γ B G j)

def TwistedGammaSubOneBound : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p → ∀ (γ : Γ p) (m : ℕ), 2 ≤ m → EpsNear m γ →
  ¬ EpsNear (m + 1) γ → ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) (Fl p)), (∀ i j, B i j ∈ OE (p := p)) →
  (∀ i j, piT z ^ p ^ m ∣ B i j - if i = j then 1 else 0) → ∃ a : ℕ, ∀ c : ℕ, BoundB z γ B a c

def Core178E : Prop := (∀ (q : ℕ) [Fact q.Prime], @GammaSubOneOrderAndInverse q _ ∧ @Theta178 q _ ∧ @AxSenTateSplitDivisibility q _ ∧ @Stab178 q _) →
  ∀ (q : ℕ) [Fact q.Prime], @TwistedGammaSubOneBound q _

def Lift178 : Prop := ∀ z : Fl p, IsZeta z → 7 ≤ p → ∀ G' : Subgroup (Γ p), G'.Normal → IsOpen (G' : Set (Γ p)) →
  ∀ (n : ℕ) (b : Fin n → Fl p) (d : Fl p), d ≠ 0 → d ∈ OE (p := p) → (∀ i, b i ∈ OE' G') →
  (∀ a : Fin n → Fl p, (∀ i, a i ∈ OE (p := p)) → ∑ i, a i * b i = 0 → ∀ i, a i = 0) →
  (∀ x ∈ OE' G', ∃ a : Fin n → Fl p, (∀ i, a i ∈ OE (p := p)) ∧ d * x = ∑ i, a i * b i) →
  ∀ γ ∈ G', ∀ B : Matrix (Fin n) (Fin n) (Fl p), (∀ i j, B i j ∈ OE (p := p)) →
  (∀ i, σF γ (b i) = ∑ j, B i j * b j) → ∀ a : ℕ, (∀ c : ℕ, BoundB z γ B a c) →
  ∃ a' : ℕ, ∀ c : ℕ,
    (∀ f, InD z (Hof p G') f → CongrModVarpiPow z c (delta z c γ f) 0 → CongrModVarpiPow z c (completedCircleMulXPow z a' f) 0) ∧
    ∀ f, InD z (Hof p G') f → ∃ d, InD z (Hof p G') d ∧ CongrModVarpiPow z c (completedCircleMulXPow z a' f) (delta z c γ d)

def Glue178 : Prop := (∀ (q : ℕ) [Fact q.Prime], @Eps178 q _ ∧ @Fin178b q _ ∧ @TwistedGammaSubOneBound q _ ∧ @Lift178 q _) →
  ∀ (q : ℕ) [Fact q.Prime], @Gap178 q _

end
end ArtinGalois.CyclotomicTiltDescent
namespace ArtinGalois.PadicHodgeTateDualityStatements
def TwistedGammaSubOneBoundAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.TwistedGammaSubOneBound q _
def Lift178C : Prop := ∀ (q : ℕ) [Fact q.Prime], @ArtinGalois.CyclotomicTiltDescent.Lift178 q _
end ArtinGalois.PadicHodgeTateDualityStatements
