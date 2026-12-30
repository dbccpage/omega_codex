import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.ShapeStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.Statement
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.HeckeCoefficientField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)

def CmL : Prop := ∀ (B : Base) (D : Datum B) (A : F0 D),
  ∃ _ : NumberField ↥(D.kF ⊔ A.M), IsCMField ↥(D.kF ⊔ A.M)

def HeckeCharSatakeParametersAlgebraic : Prop := AutomorphicInputs → ∀ (L : Fld) [NumberField L] [IsTotallyComplex L] (χ : RamanujanSelberg.G L 1 → ℂ)
  (n : (L →+* ℂ) → ℤ), IsAlmostSphericalCuspForm χ → (∀ e, HasEmbeddingParameter e χ {(2 * n e, 0)}) →
  ∃ E : Subfield ℂ, FiniteDimensional ℚ E ∧ ∀ (w : RamanujanSelberg.Pl L) (a : Multiset ℂ), SatAt w χ a → ∀ z ∈ a, z ∈ E

def Bridge : Prop := AutomorphicInputs → ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (L : Fld) [NumberField L] (ρ : Rep p 1)
  (χ : RamanujanSelberg.G L 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ), ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ, h⟩ ρ →
  ∀ (P : Ideal Zb) (g : AbsGaloisRat) (m : ℕ), P.IsMaximal → (p : Zb) ∉ P → g ∈ Gal L →
    (∀ x : Zb, g • x - x ^ (DworkFamily.St.qN L P ^ m) ∈ P) → (∀ h ∈ DworkFamily.St.Ine P ⊓ Gal L, ρ h = 1) →
    ∃ (w : RamanujanSelberg.Pl L) (a : Multiset ℂ), SatAt w χ a ∧
      ∃ z ∈ a, ι ((ρ g).val 0 0) = z ^ m ∨ ι ((ρ g).val 0 0) * z ^ m = 1

def N_Bridge : Prop := ArtinGalois.Fam.InducedDetHeckeCharacter.RankOneUnramifiedCompatibility → Bridge
def CMFieldReduction : Prop := ArtinGalois.Fam.GaloisReciprocityTransfer.CompositumCMStructure → CmL
def N_join : Prop := ArtinGalois.Fam.GaloisReciprocityTransfer.CompositumCMStructure → HeckeCharSatakeParametersAlgebraic → ArtinGalois.Fam.InducedDetHeckeCharacter.RankOneUnramifiedCompatibility → ArtinGalois.Fam.BlockValuations.NField
end ArtinGalois.Fam.HeckeCoefficientField
