import Mathlib
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.WeightTwoLargePrimes
open NumberField IsDedekindDomain Filter
open scoped NNReal Pointwise
noncomputable section
namespace SerreModularityOrdinary
open TotallyRealEllipticStatement GT

abbrev PadicAlgClIntegers₂ (p : ℕ) [Fact p.Prime] : ValuationSubring (PadicAlgCl p) :=
  (Valued.v : Valuation (PadicAlgCl p) ℝ≥0).valuationSubring

abbrev PadicAlgClResidueField (p : ℕ) [Fact p.Prime] : Type := IsLocalRing.ResidueField (PadicAlgClIntegers₂ p)

def CongBar {p : ℕ} [Fact p.Prime] (a : PadicAlgCl p) (x : PadicAlgClResidueField p) : Prop :=
  ∃ h : a ∈ PadicAlgClIntegers₂ p, IsLocalRing.residue (PadicAlgClIntegers₂ p) ⟨a, h⟩ = x

section modp
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {p : ℕ} [Fact p.Prime]

def ContinuousBar (r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField p)) : Prop :=
  IsOpen (r.ker : Set Gal(L/F))

def BigImageBar (r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField p)) : Prop :=
  ∃ g : GL (Fin 2) (PadicAlgClResidueField p), ∀ h : GL (Fin 2) (PadicAlgClResidueField p), h.val.det = 1 →
    (∀ i j, h.val i j ∈ (⊥ : Subfield (PadicAlgClResidueField p))) → g * h * g⁻¹ ∈ r.range

def OddBar (r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField p)) : Prop :=
  ∀ (φ : L →+* ℂ) (c : Gal(L/F)), ComplexEmbedding.IsConj φ c → (r c).val.det = -1

def TwistNonsplitAt (r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField p)) (P : Ideal (𝓞 L)) : Prop :=
  (∃ (χ : MulAction.stabilizer Gal(L/F) P →* (PadicAlgClResidueField p)ˣ) (g : GL (Fin 2) (PadicAlgClResidueField p)),
    ∀ σ : MulAction.stabilizer Gal(L/F) P,
      (g * r σ * g⁻¹).val 1 0 = 0 ∧ (g * r σ * g⁻¹).val 1 1 = χ σ ∧
      ∀ (ζ : L) (a : ℕ), IsPrimitiveRoot ζ p → (σ : Gal(L/F)) ζ = ζ ^ a →
        (g * r σ * g⁻¹).val 0 0 = χ σ * (a : PadicAlgClResidueField p)) ∧
  ¬ ∃ k : GL (Fin 2) (PadicAlgClResidueField p), ∀ σ : MulAction.stabilizer Gal(L/F) P,
      (k * r σ * k⁻¹).val 0 1 = 0 ∧ (k * r σ * k⁻¹).val 1 0 = 0
end modp

def SerreBar : Prop :=
  ∃ C : ℕ, ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : ℕ) [Fact p.Prime], C < p → CycloBig F L p →
  ∀ (r : Gal(L/F) →* GL (Fin 2) (PadicAlgClResidueField p)), ContinuousBar r → BigImageBar r → OddBar r →
  (∀ (P : Ideal (𝓞 L)) [P.IsPrime], (p : 𝓞 L) ∈ P → ¬ TwistNonsplitAt r P) →
  ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ φ : G F → ℂ, IsHilbertForm φ ∧
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∃ c : ℂ,
      UnramifiedAt φ v ∧ HeckeEigen φ v c ∧
      ∀ Φ : ArtinSatoTate.FrobAt L v, CongBar (ι.symm c) (r (Φ.σ : Gal(L/F))).val.trace
end SerreModularityOrdinary
