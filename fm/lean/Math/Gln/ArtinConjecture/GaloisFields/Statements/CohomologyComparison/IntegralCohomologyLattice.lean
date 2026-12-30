import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.RegularAlgebraicWeight
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.CoefficientStability
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralStability
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.Intg
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open DworkFamily.St (Fld Qb Zb Ql)
def PadicIntegersInComplex (B : Base) : Subring ℂ := (Zbp B).map (B.iC : Ql B.p →+* ℂ)

section
variable {B : Base} {D : Datum B} (W0 : BasicWeightData D)

def BasicWeightComplexSpace : Type := ↥(WeylModuleTensorSpan (WFb W0))

instance : AddCommGroup (BasicWeightComplexSpace W0) := inferInstanceAs (AddCommGroup ↥(WeylModuleTensorSpan (WFb W0)))
instance : Module ℂ (BasicWeightComplexSpace W0) :=
  (Module.compHom ↥(WeylModuleTensorSpan (WFb W0)) (B.iC.symm : ℂ →+* Ql B.p) : Module ℂ ↥(WeylModuleTensorSpan (WFb W0)))

def vv : BasicWeightComplexSpace W0 →+ AmbientWeightTensorSpace (WFb W0) := (WeylModuleTensorSpan (WFb W0)).subtype.toAddMonoidHom


lemma vv_injective : Function.Injective (vv W0) := Subtype.val_injective

def complexWeightRep : Representation ℂ (GL (Fin D.N) D.K) (BasicWeightComplexSpace W0) where
  toFun γ :=
    { toFun := fun x => ⟨weylModuleRationalRepresentation D (WFb W0) γ x.1, ArtinGaloisProofs.CoefficientRepMembership.coefficient_rep_mem_subspace (WFb W0) (diagonalPadicEmbedding D γ) x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun z x => vv_injective W0 (map_smul (weylModuleRationalRepresentation D (WFb W0) γ) (B.iC.symm z) x.1) }
  map_one' := LinearMap.ext fun x => Subtype.ext (by
    show weylModuleRationalRepresentation D (WFb W0) 1 x.1 = x.1
    rw [map_one]; rfl)
  map_mul' γ γ' := LinearMap.ext fun x => Subtype.ext (by
    show weylModuleRationalRepresentation D (WFb W0) (γ * γ') x.1 = weylModuleRationalRepresentation D (WFb W0) γ (weylModuleRationalRepresentation D (WFb W0) γ' x.1)
    rw [map_mul]; rfl)


def InLat (F : FiniteAdelicGL₁₁ D → BasicWeightComplexSpace W0) : Prop :=
  ∀ g : FiniteAdelicGL₁₁ D, WeylModulePadicRepresentation (WFb W0) (pPart D g⁻¹) (vv W0 (F g)) ∈ WeylModuleLattice (Zbp B) (WFb W0)

def LatticeValuedClasses (U : Subgroup (FiniteAdelicGL₁₁ D)) (i : ℕ) : Set (HcV D U (complexWeightRep W0) i) :=
  {x | ∃ z : groupCohomology.cocycles (Rep.of (DiagonalInvariantFunctionsRep D U (complexWeightRep W0))) i,
    groupCohomology.π (Rep.of (DiagonalInvariantFunctionsRep D U (complexWeightRep W0))) i z = x ∧
    ∀ tup : Fin i → GL (Fin D.N) D.K,
      InLat W0 ((groupCohomology.iCocycles (Rep.of (DiagonalInvariantFunctionsRep D U (complexWeightRep W0))) i z tup : LevelInvariantFunctions₂ D (R := ℂ) (M := BasicWeightComplexSpace W0) U) : FiniteAdelicGL₁₁ D → BasicWeightComplexSpace W0)}

def IntegralCohomologySpan (U : Subgroup (FiniteAdelicGL₁₁ D)) (i : ℕ) : Submodule (PadicIntegersInComplex B) (HcV D U (complexWeightRep W0) i) := Submodule.span (PadicIntegersInComplex B) (LatticeValuedClasses W0 U i)

end
def LatFin : Prop := ∀ {B : Base} (D : Datum B) (W0 : BasicWeightData D) (U : Subgroup (FiniteAdelicGL₁₁ D))
  (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K)),
  ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S → (∀ u ∈ U, IsIntegralAboveP (pPart D u)) →
    (IntegralCohomologySpan W0 U D.β).FG ∧ Submodule.span ℂ (IntegralCohomologySpan W0 U D.β : Set (HcV D U (complexWeightRep W0) D.β)) = ⊤
end ArtinGalois.Fam.Intg
namespace ArtinGalois.Fam
def EigenvalueIntegralOfLattice : Prop := (∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) → Intg.LatFin → HeckeEigenvalueIntegral
end ArtinGalois.Fam
