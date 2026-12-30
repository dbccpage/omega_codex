import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Strictness
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open scoped TensorProduct
open ArtinGalois.AinfAnnulus
namespace ArtinGalois.CircleBaseChangeModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CircleM2 : Prop :=
  7 ≤ p → ArtinGalois.AnnulusStrictnessInputs.Strict p → ArtinGalois.AnnulusStrictnessInputs.ContMult p → @ArtinGalois.FrobeniusAnnulusCircle.Circ178 p _ → @ArtinGalois.FrobeniusAnnulusCircle.Open178 p _ → AnnulusQuotModPIsoCircle p →
  ∀ (H G' : Subgroup (Γ p)), IsOpen (H : Set (Γ p)) → G'.Normal → IsOpen (G' : Set (Γ p)) → G' ≤ H →
  ∃ (G'' : Subgroup (Γ p)) (a c : ℕ), G'' ≤ G' ∧ G''.Normal ∧
  ∀ (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R] [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R],
    (∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) → PolynomialVariableImage p R ^ c ∣ (p : R) →
    ∀ (d : ℕ) (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R),
      ρ 1 = 1 → (∀ g ∈ H, ∀ h ∈ H, ρ (g * h) = ρ g * ρ h) →
      (∀ k, ∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, ∀ i j, ρ g i j - ρ g₀ i j ∈ Ideal.span {PolynomialVariableImage p R} ^ k) →
      (∀ g ∈ G', ∀ i j, ρ g i j - (1 : Matrix (Fin d) (Fin d) R) i j ∈ Ideal.span {PolynomialVariableImage p R} ^ c) →
      (∀ g k, th g - thetaTr p (PolynomialVariableImage p R) g k ∈ Ideal.span {PolynomialVariableImage p R} ^ k) →
      (∀ w : Fin d → AnnulusBaseChange p R, (∀ g ∈ G'', tensorAnnulusAction p R ρ th g w - w ∈ Set.range (toTensorAnnulus p R)) →
        w ∈ Set.range (toTensorAnnulus p R)) ∧
      ∀ y' : Γ p → Fin d → AnnulusBaseChange p R, IsCoc (AnnulusBaseChangeX p R) H (tensorAnnulusAction p R ρ th) y' →
        ∃ w : Fin d → AnnulusBaseChange p R, ∀ g ∈ G'',
          AnnulusBaseChangeX p R ^ a • y' g - (tensorAnnulusAction p R ρ th g w - w) ∈ Set.range (toTensorAnnulus p R)

def AnnulusXTorsionFreeComplete : Prop :=
  7 ≤ p → AnnulusQuotModPIsoCircle p →
  ∀ (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R] [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R],
    (∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) → PolynomialVariableImage p R ∣ (p : R) →
    (∀ y : AnnulusBaseChange p R, AnnulusBaseChangeX p R * y = 0 → y = 0) ∧ IsAdicComplete (Ideal.span {AnnulusBaseChangeX p R}) (AnnulusBaseChange p R)

def Split : Prop :=
  7 ≤ p → AnnulusQuotModPIsoCircle p →
  ∃ z : Fl p, ArtinGalois.FrobeniusAnnulusCircle.IsZeta z ∧
  ∀ (n : ℕ) (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R] [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R],
    (∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) → PolynomialVariableImage p R ^ n ∣ (p : R) →
    ∃ (ι : Type) (E : AnnulusBaseChange p R → (ι →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p)),
      (∀ (y y' : AnnulusBaseChange p R) (i : ι), ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (y + y') i) (E y i + E y' i)) ∧
      (∀ x : ι →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p, ∃ y : AnnulusBaseChange p R, ∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E y i) (x i)) ∧
      (∀ m ≤ n, ∀ y : AnnulusBaseChange p R,
        (∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z m (E y i) 0) ↔ ∃ r : R, y - ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ m) ∧
      (∀ (y : AnnulusBaseChange p R) (i : ι), ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (AnnulusBaseChangeX p R * y) i) (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 (E y i))) ∧
      ∀ (g : Γ p) (y : AnnulusBaseChange p R) (i : ι),
        ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g y) i) (ArtinGalois.FrobeniusAnnulusCircle.act z n g (E y i))

def Sum : Prop :=
  ∀ (z : Fl p) (G'' : Subgroup (Γ p)), IsOpen (G'' : Set (Γ p)) → ∀ a c : ℕ,
    (∀ y : Γ p → ArtinGalois.FrobeniusAnnulusCircle.Circ p,
      (∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀, ArtinGalois.FrobeniusAnnulusCircle.Cong z c (y g) (y g₀)) →
      (∀ g ∈ G'', ∀ h ∈ G'', ArtinGalois.FrobeniusAnnulusCircle.Cong z c (y (g * h)) (y g + ArtinGalois.FrobeniusAnnulusCircle.act z c g (y h))) →
        ∃ w, ∀ g ∈ G'', ArtinGalois.FrobeniusAnnulusCircle.Cong z c (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z a (y g)) (ArtinGalois.FrobeniusAnnulusCircle.act z c g w - w)) →
    ∀ (ι : Type) (y : Γ p → ι →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p),
      (∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀, ∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z c (y g i) (y g₀ i)) →
      (∀ g ∈ G'', ∀ h ∈ G'', ∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z c (y (g * h) i) (y g i + ArtinGalois.FrobeniusAnnulusCircle.act z c g (y h i))) →
        ∃ w : ι →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p, ∀ g ∈ G'', ∀ i,
          ArtinGalois.FrobeniusAnnulusCircle.Cong z c (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z a (y g i)) (ArtinGalois.FrobeniusAnnulusCircle.act z c g (w i) - w i)

end
end ArtinGalois.CircleBaseChangeModule

namespace ArtinGalois.PadicHodgeTateDualityStatements
def CircleModuleBaseChangeAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.CircleBaseChangeModule.CircleM2 q
def AnnulusXTorsionFreeCompleteAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.CircleBaseChangeModule.AnnulusXTorsionFreeComplete q
def SplitC : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.CircleBaseChangeModule.Split q
def CircleModuleSumAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.CircleBaseChangeModule.Sum q
def CircAsmC : Prop := AnnulusXTorsionFreeCompleteAllPrimes → SplitC → CircleModuleSumAllPrimes → CircleModuleBaseChangeAllPrimes
end ArtinGalois.PadicHodgeTateDualityStatements

namespace ArtinGalois.CircleBaseChangeModule
def Thm4j2 : Prop := (∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AnnulusStrictnessInputs.Strict q ∧ ArtinGalois.AnnulusStrictnessInputs.ContMult q ∧ CircleM2 q ∧ (7 ≤ q → @ArtinGalois.FrobeniusAnnulusCircle.Circ178 q _) ∧
  @ArtinGalois.FrobeniusAnnulusCircle.Open178 q _ ∧ ArtinGalois.AinfAnnulus.AnnulusQuotModPIsoCircle q) → ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AinfAnnulus.AnnulusCohomologyBound q
end ArtinGalois.CircleBaseChangeModule
