import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.BaseChange
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinGalois.AinfAnnulus
noncomputable section

section Gen
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def ModX (x : R) (k : ℕ) (m m' : M) : Prop := m - m' ∈ (Ideal.span {x} ^ k) • (⊤ : Submodule R M)

variable {p : ℕ} [Fact p.Prime]

def IsCoc (x : R) (H : Subgroup (Γ p)) (ρ : Γ p → M → M) (y : Γ p → M) : Prop :=
  (∀ k, ∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, ModX x k (y g) (y g₀)) ∧
    ∀ g ∈ H, ∀ h ∈ H, y (g * h) = y g + ρ g (y h)

def IsCob (H : Subgroup (Γ p)) (ρ : Γ p → M → M) (y : Γ p → M) : Prop := ∃ w, ∀ g ∈ H, y g = ρ g w - w
end Gen

variable (p : ℕ) [Fact p.Prime]

def AnnulusQuotModPIsoCircle : Prop :=
  (∀ z : Fl p, ArtinGalois.FrobeniusAnnulusCircle.IsZeta z → ∃ Φ : Q p →+ ArtinGalois.FrobeniusAnnulusCircle.Circ p, Function.Surjective Φ ∧
    (∀ q, Φ q = 0 ↔ ∃ (a : Q p) (r : Polynomial ℤ_[p]), q = (p : Q p) * a + algebraMap _ (Q p) r) ∧
    (∀ q, Φ (X p * q) = ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 (Φ q)) ∧
    ∀ (g : Γ p) (q : Q p), Φ (annulusGaloisAction p g q) = ArtinGalois.FrobeniusAnnulusCircle.untwistedCircleAction z g (Φ q)) ∧
  ∀ y : N p, (p : Polynomial ℤ_[p]) • y = 0 → y = 0

section T4
variable (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

def ιQ : R →+* AnnulusBaseChange p R := (iRC p R).comp (algebraMap R (AdicCompletion (Ideal.span {PolynomialVariableImage p R}) R))

def AnnulusBaseChangeX : AnnulusBaseChange p R := ιQ p R (PolynomialVariableImage p R)

def twistedMatrixAction {d : ℕ} (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) (v : Fin d → R) : Fin d → R :=
  th g • (ρ g).mulVec v

def tensorAnnulusAction {d : ℕ} (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) (v : Fin d → AnnulusBaseChange p R) :
    Fin d → AnnulusBaseChange p R :=
  ιQ p R (th g) • ((ρ g).map (ιQ p R)).mulVec fun i => annulusBaseChangeAction p R g (v i)

def toTensorAnnulus {d : ℕ} (v : Fin d → R) : Fin d → AnnulusBaseChange p R := fun i => ιQ p R (v i)
end T4

def AnnulusCohomologyBound : Prop :=
  7 ≤ p → @ArtinGalois.FrobeniusAnnulusCircle.Circ178 p _ → @ArtinGalois.FrobeniusAnnulusCircle.Open178 p _ → AnnulusQuotModPIsoCircle p →
  ∀ (H G' : Subgroup (Γ p)), IsOpen (H : Set (Γ p)) → G'.Normal → IsOpen (G' : Set (Γ p)) → G' ≤ H →
  ∃ c : ℕ, ∀ (R : Type) [CommRing R] [Algebra (Polynomial ℤ_[p]) R] [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R],
    (∀ r : R, PolynomialVariableImage p R * r = 0 → r = 0) → PolynomialVariableImage p R ^ c ∣ (p : R) →
    ∀ (d : ℕ) (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R),
      ρ 1 = 1 → (∀ g ∈ H, ∀ h ∈ H, ρ (g * h) = ρ g * ρ h) →
      (∀ k, ∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, ∀ i j, ρ g i j - ρ g₀ i j ∈ Ideal.span {PolynomialVariableImage p R} ^ k) →
      (∀ g ∈ G', ∀ i j, ρ g i j - (1 : Matrix (Fin d) (Fin d) R) i j ∈ Ideal.span {PolynomialVariableImage p R} ^ c) →
      (∀ g k, th g - thetaTr p (PolynomialVariableImage p R) g k ∈ Ideal.span {PolynomialVariableImage p R} ^ k) →
      ∃ b : ℕ,
        (∀ y : Γ p → Fin d → R, IsCoc (PolynomialVariableImage p R) H (twistedMatrixAction p R ρ th) y →
          IsCob H (tensorAnnulusAction p R ρ th) (fun g => toTensorAnnulus p R (y g)) → IsCob H (twistedMatrixAction p R ρ th) (PolynomialVariableImage p R ^ b • y)) ∧
        ∀ y' : Γ p → Fin d → AnnulusBaseChange p R, IsCoc (AnnulusBaseChangeX p R) H (tensorAnnulusAction p R ρ th) y' →
          ∃ (y : Γ p → Fin d → R) (w : Fin d → AnnulusBaseChange p R), IsCoc (PolynomialVariableImage p R) H (twistedMatrixAction p R ρ th) y ∧
            ∀ g ∈ H, AnnulusBaseChangeX p R ^ b • y' g = toTensorAnnulus p R (y g) + (tensorAnnulusAction p R ρ th g w - w)

end
end ArtinGalois.AinfAnnulus
