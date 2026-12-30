import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import Gln.ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

def HeckeCharOfDeRhamCharacter : Prop := ∀ (B : Base) (K : Fld) [NumberField K] [IsCMField K],
  ∀ (ψ : Rep B.p 1) (k : (Qb →+* Ql B.p) → ℤ), DworkFamily.St.IsRep K ψ →
    (∀ P, ArtinGalois.Data.Over B.p P → ∀ j, DworkFamily.St.Ind j P → DworkFamily.St.IsDeRhamLocalRep (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j ψ) ∧ ∀ γ : DworkFamily.St.Γ B.p,
      DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j K P) (DworkFamily.St.pullbackToLocalGalois j ψ) γ {-(k ((γ : Ql B.p →+* Ql B.p).comp j))}) →
    (∀ (σ : Qb →+* Ql B.p) c, RegularReciprocity.St.IsComplexConjugationElement c → (∀ z, B.iC (σ (c z)) = star (B.iC (σ z))) → k σ + k (σ.comp (c : Qb →+* Qb)) = 0) →
    ∃ (χ : RamanujanSelberg.G K 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ), ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, h⟩ ψ ∧
      ∀ σ : Qb →+* Ql B.p, HasEmbeddingParameter ((B.iC.toRingHom.comp σ).comp (algebraMap K Qb)) χ {(2 * k σ, 0)}
def HeckeCharNormCompositionExact : Prop := ∀ (K K' : Fld) [NumberField K] [NumberField K'] [IsTotallyComplex K] (h : K ≤ K') (χ : RamanujanSelberg.G K 1 → ℂ), IsAlmostSphericalCuspForm χ →
  ∃ χ' : RamanujanSelberg.G K' 1 → ℂ, IsCuspidalBaseChange₃ χ χ' ∧ (∀ (e' : K' →+* ℂ) P, HasEmbeddingParameter (rs h e') χ P → HasEmbeddingParameter e' χ' P) ∧
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ (w : RamanujanSelberg.Pl K) (w' : RamanujanSelberg.Pl K') (e : LocalCorrespondence.Ext (lf w) (lf w')) V V', EOv h e →
      ArtinGalois.Aut.HasFiniteLocalParameter r w χ V → LocalCorrespondence.WD.IsRes e V V' → ArtinGalois.Aut.HasFiniteLocalParameter r w' χ' V'
def ArtinReciprocityTotallyComplex : Prop := ∀ (B : Base) (K : Fld) [NumberField K] [IsTotallyComplex K],
  (∀ ρ : Rep B.p 1, DworkFamily.St.IsRep K ρ → (∃ m, 0 < m ∧ ∀ g ∈ Gal K, ρ g ^ m = 1) →
    ∃ (χ : RamanujanSelberg.G K 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ), ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, h⟩ ρ ∧ ∀ e, HasEmbeddingParameter e χ {(0, 0)}) ∧
  ∀ (χ : RamanujanSelberg.G K 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ), ArtinGalois.Aut.Sph χ → (∀ e, HasEmbeddingParameter e χ {(0, 0)}) →
    ∃ ρ : Rep B.p 1, (∃ m, 0 < m ∧ ∀ g ∈ Gal K, ρ g ^ m = 1) ∧ ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, h⟩ ρ
def CentralCharacterRankOneForm : Prop := ∀ (K : Fld) [NumberField K] [IsTotallyComplex K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ), 0 < n → IsAlmostSphericalCuspForm φ →
  ∃ χ : RamanujanSelberg.G K 1 → ℂ, IsAlmostSphericalCuspForm χ ∧ (∀ z g, φ (RamanujanSelberg.blockScalarDiagonal n z * g) = χ (RamanujanSelberg.blockScalarDiagonal 1 z) * φ g) ∧
    (∀ e P, HasEmbeddingParameter e φ P → HasEmbeddingParameter e χ {P.sum}) ∧ (∀ w a, SatAt w φ a → SatAt w χ {a.prod}) ∧
    ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ w V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ∃ V1, ArtinGalois.Aut.HasFiniteLocalParameter r w χ V1 ∧ ∀ u, V1.ρ u 0 0 = (V.ρ u).det
def InHecke2 : Prop := HeckeCharOfDeRhamCharacter ∧ HeckeCharNormCompositionExact ∧ ArtinReciprocityTotallyComplex ∧ CentralCharacterRankOneForm
end ArtinGalois.Fam
