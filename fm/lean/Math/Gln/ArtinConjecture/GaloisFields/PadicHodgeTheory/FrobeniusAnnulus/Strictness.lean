import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Cocycles
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open scoped TensorProduct
open ArtinGalois.AinfAnnulus
namespace ArtinGalois.AnnulusStrictnessInputs
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Strict : Prop :=
  7 ≤ p → AnnulusQuotModPIsoCircle p →
  ∀ (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R] [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R],
    (∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) → PolynomialVariableImage p R ∣ (p : R) →
    ∀ (r : R) (k : ℕ), ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k → r ∈ Ideal.span {PolynomialVariableImage p R} ^ k

def ContMult : Prop :=
  7 ≤ p →
  ∀ (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R] [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R],
    (∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) → PolynomialVariableImage p R ∣ (p : R) →
    (∀ (g h : Γ p) (y : AnnulusBaseChange p R), annulusBaseChangeAction p R (g * h) y = annulusBaseChangeAction p R g (annulusBaseChangeAction p R h y)) ∧
    (∀ (g : Γ p) (r : R), annulusBaseChangeAction p R g (ιQ p R r) = ιQ p R r) ∧
    (∀ (y : AnnulusBaseChange p R) (k : ℕ) (g₀ : Γ p), ∀ᶠ g in 𝓝 g₀,
      annulusBaseChangeAction p R g y - annulusBaseChangeAction p R g₀ y ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k) ∧
    ∀ th : Γ p → R, (∀ g k, th g - thetaTr p (PolynomialVariableImage p R) g k ∈ Ideal.span {PolynomialVariableImage p R} ^ k) →
      (∀ g h : Γ p, th (g * h) = th g * th h) ∧
      ∀ (k : ℕ) (g₀ : Γ p), ∀ᶠ g in 𝓝 g₀, th g - th g₀ ∈ Ideal.span {PolynomialVariableImage p R} ^ k

def CircleM : Prop :=
  7 ≤ p → @ArtinGalois.FrobeniusAnnulusCircle.Circ178 p _ → @ArtinGalois.FrobeniusAnnulusCircle.Open178 p _ → AnnulusQuotModPIsoCircle p →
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

end
end ArtinGalois.AnnulusStrictnessInputs

namespace ArtinGalois.AnnulusStrictnessInputs
def AnnulusCohomologyBoundOfStrict : Prop := (∀ (q : ℕ) [Fact q.Prime], Strict q ∧ ContMult q ∧ CircleM q) → ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AinfAnnulus.AnnulusCohomologyBound q
end ArtinGalois.AnnulusStrictnessInputs
namespace ArtinGalois.PadicHodgeTateDualityStatements
def StrictC : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AnnulusStrictnessInputs.Strict q
def ContMultC : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AnnulusStrictnessInputs.ContMult q
def CircleModuleAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AnnulusStrictnessInputs.CircleM q
end ArtinGalois.PadicHodgeTateDualityStatements
