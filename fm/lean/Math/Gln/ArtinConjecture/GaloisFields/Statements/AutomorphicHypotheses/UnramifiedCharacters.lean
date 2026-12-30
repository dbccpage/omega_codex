import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.RankOneClassFieldTheory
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

def InUnr : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (ψ : Rep p 1), DworkFamily.St.IsRep K ψ → RegularReciprocity.St.IsUnramifiedAlmostEverywhere K ψ
def HeckeCharOfUnramifiedAlmostEverywhere : Prop := InUnr → HeckeCharOfDeRhamCharacter
end ArtinGalois.Fam
