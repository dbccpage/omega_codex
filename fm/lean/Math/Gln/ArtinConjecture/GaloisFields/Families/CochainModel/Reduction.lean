import Gln.ArtinConjecture.GaloisFields.Families.CochainModel.HomotopyEquivalence
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
open scoped Classical
namespace ArtinGaloisProofs.CochainModelStabilisers
open ArtinGalois.Fam IntegralDuality IntegralDuality.FreeResolutionFromExactness IntegralDuality.IntegralCochainIdentification ArtinGaloisProofs.HomComplexBarResolution ArtinGaloisProofs.ShapiroCochainLevel

section nat
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)
variable {R' M' : Type} [CommRing R'] [AddCommGroup M'] [Module R' M'] (ρ' : Representation R' U M')
variable (qq : M →+ M') (hq : ∀ u m, qq (ρ u m) = ρ' u (qq m))

def pointwiseReductionHom : Fu D U ρ →+ Fu D U ρ' where
  toFun f := ⟨fun x => qq (f.1 x), fun u x => by
    show qq (f.1 (x * u)) = ρ' u⁻¹ (qq (f.1 x))
    rw [f.2, hq]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero qq)
  map_add' f f' := Subtype.ext (funext fun x => map_add qq (f.1 x) (f'.1 x))

def qFu : intRep₂ (EquivariantFunctionsRep D U ρ) ⟶ intRep₂ (EquivariantFunctionsRep D U ρ') :=
  Rep.ofHom ⟨intLinearMapOfAddHom (pointwiseReductionHom ρ ρ' qq hq), fun γ => DFunLike.ext _ _ fun f => rfl⟩

theorem qFu_apply (f : Fu D U ρ) (x : FiniteAdelicGL₁₁ D) : ((qFu ρ ρ' qq hq).hom f : Fu D U ρ').1 x = qq (f.1 x) := rfl

variable {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)

def qS (i : Fin r) : intRep₂ (stabRep D U ρ (g i)) ⟶ intRep₂ (stabRep D U ρ' (g i)) :=
  Rep.ofHom ⟨intLinearMapOfAddHom qq, fun s => DFunLike.ext _ _ fun m => hq _ m⟩

theorem qS_hom_apply (i : Fin r) (m : M) : (qS ρ ρ' qq hq g i).hom m = qq m := rfl

variable (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)
  (Fr : ∀ i, FiniteFreeGroupRingResolution (arithmeticStabiliser D U (g i)) PUnit)

theorem freeLiftLEquiv_symm_naturality {α : Type} (y : α → Fu D U ρ) (y' : α → Fu D U ρ') (h : ∀ a, y' a = (qFu ρ ρ' qq hq).hom (y a)) :
    (Rep.freeLiftLEquiv ℤ (GL (Fin D.N) D.K) α (intRep₂ (EquivariantFunctionsRep D U ρ'))).symm y' =
      (Rep.freeLiftLEquiv ℤ (GL (Fin D.N) D.K) α (intRep₂ (EquivariantFunctionsRep D U ρ))).symm y ≫ qFu ρ ρ' qq hq := by
  apply (Rep.freeLiftLEquiv ℤ (GL (Fin D.N) D.K) α (intRep₂ (EquivariantFunctionsRep D U ρ'))).injective
  rw [LinearEquiv.apply_symm_apply]
  funext a
  rw [h a]
  show _ = (qFu ρ ρ' qq hq).hom (((Rep.freeLiftLEquiv ℤ (GL (Fin D.N) D.K) α (intRep₂ (EquivariantFunctionsRep D U ρ))).symm y).hom
    (Finsupp.single a (MonoidAlgebra.single 1 1)))
  rw [freeLift_symm_apply_single, one_smul, map_one]; rfl

theorem frobeniusReciprocityMap_naturality {P : Rep ℤ (GL (Fin D.N) D.K)} (f : P ⟶ intRep₂ (EquivariantFunctionsRep D U ρ)) (i : Fin r) :
    frobeniusReciprocityMap ρ' g (f ≫ qFu ρ ρ' qq hq) i = frobeniusReciprocityMap ρ g f i ≫ qS ρ ρ' qq hq g i := rfl

theorem frobInv_nat {P : Rep ℤ (GL (Fin D.N) D.K)}
    (ψ : ∀ i, Rep.res (arithmeticStabiliser D U (g i)).subtype P ⟶ intRep₂ (stabRep D U ρ (g i))) :
    frobInv ρ' g hcov hdis (fun i => ψ i ≫ qS ρ ρ' qq hq g i) = frobInv ρ g hcov hdis ψ ≫ qFu ρ ρ' qq hq := by
  conv_rhs => rw [← frobeniusReciprocityMap_leftInverse ρ' g hcov hdis (frobInv ρ g hcov hdis ψ ≫ qFu ρ ρ' qq hq)]
  congr 1
  funext i
  rw [frobeniusReciprocityMap_naturality, frobeniusReciprocityMap_rightInverse]

theorem cochainStabiliserHomotopyEquiv_hom_nat (q : ℕ) (y : (LevelCochainComplex₃ D U ρ).X q) (y' : (LevelCochainComplex₃ D U ρ').X q)
    (hy : ∀ σ x, ((y' : (Fin q → GL (Fin D.N) D.K) → Fu D U ρ') σ).1 x =
      qq (((y : (Fin q → GL (Fin D.N) D.K) → Fu D U ρ) σ).1 x)) (i : Fin r) :
    ((((cochainStabiliserHomotopyEquiv ρ' g hcov hdis Fr).hom.f q).hom y') i : (freeResolutionComplex (Fr i)).X q ⟶ intRep₂ (stabRep D U ρ' (g i))) =
      ((((cochainStabiliserHomotopyEquiv ρ g hcov hdis Fr).hom.f q).hom y) i : (freeResolutionComplex (Fr i)).X q ⟶ intRep₂ (stabRep D U ρ (g i))) ≫
        qS ρ ρ' qq hq g i := by
  show (barComparisonHomotopyEquiv _ (Fr i)).hom.f q ≫ frobeniusReciprocityMap ρ' g ((Rep.freeLiftLEquiv ℤ _ _ (intRep₂ (EquivariantFunctionsRep D U ρ'))).symm y') i =
    ((barComparisonHomotopyEquiv _ (Fr i)).hom.f q ≫ frobeniusReciprocityMap ρ g ((Rep.freeLiftLEquiv ℤ _ _ (intRep₂ (EquivariantFunctionsRep D U ρ))).symm y) i) ≫
      qS ρ ρ' qq hq g i
  rw [freeLiftLEquiv_symm_naturality ρ ρ' qq hq y y' (fun σ => Subtype.ext (funext (hy σ))), frobeniusReciprocityMap_naturality]
  exact (Category.assoc _ _ _).symm

theorem cochainStabiliserHomotopyEquiv_inv_nat (q : ℕ) (x : (piCochainComplex₂ (fun i => cx (stabRep D U ρ (g i)) (freeResolutionComplex (Fr i)))).X q)
    (x' : (piCochainComplex₂ (fun i => cx (stabRep D U ρ' (g i)) (freeResolutionComplex (Fr i)))).X q)
    (hx : ∀ i, (x' i : (freeResolutionComplex (Fr i)).X q ⟶ intRep₂ (stabRep D U ρ' (g i))) =
      (x i : (freeResolutionComplex (Fr i)).X q ⟶ intRep₂ (stabRep D U ρ (g i))) ≫ qS ρ ρ' qq hq g i)
    (σ : Fin q → GL (Fin D.N) D.K) (z : FiniteAdelicGL₁₁ D) :
    ((((cochainStabiliserHomotopyEquiv ρ' g hcov hdis Fr).inv.f q).hom x' : (Fin q → GL (Fin D.N) D.K) → Fu D U ρ') σ).1 z =
      qq (((((cochainStabiliserHomotopyEquiv ρ g hcov hdis Fr).inv.f q).hom x : (Fin q → GL (Fin D.N) D.K) → Fu D U ρ) σ).1 z) := by
  show ((frobInv ρ' g hcov hdis (fun i => (barComparisonHomotopyEquiv _ (Fr i)).inv.f q ≫ x' i)).hom
      (Finsupp.single σ (MonoidAlgebra.single 1 1)) : Fu D U ρ').1 z =
    qq (((frobInv ρ g hcov hdis (fun i => (barComparisonHomotopyEquiv _ (Fr i)).inv.f q ≫ x i)).hom
      (Finsupp.single σ (MonoidAlgebra.single 1 1)) : Fu D U ρ).1 z)
  have e : (fun i => ((barComparisonHomotopyEquiv _ (Fr i)).inv.f q ≫ (x' i : (freeResolutionComplex (Fr i)).X q ⟶ intRep₂ (stabRep D U ρ' (g i))) :
      Rep.res (arithmeticStabiliser D U (g i)).subtype ((Rep.barComplex ℤ (GL (Fin D.N) D.K)).X q) ⟶ intRep₂ (stabRep D U ρ' (g i)))) =
      fun i => (((barComparisonHomotopyEquiv _ (Fr i)).inv.f q ≫ (x i : (freeResolutionComplex (Fr i)).X q ⟶ intRep₂ (stabRep D U ρ (g i))) :
        Rep.res (arithmeticStabiliser D U (g i)).subtype ((Rep.barComplex ℤ (GL (Fin D.N) D.K)).X q) ⟶ intRep₂ (stabRep D U ρ (g i)))) ≫
        qS ρ ρ' qq hq g i := funext fun i => by
    rw [hx i]; exact (Category.assoc _ _ _).symm
  have key := (congrArg (frobInv ρ' g hcov hdis) e).trans (frobInv_nat ρ ρ' qq hq g hcov hdis _)
  exact congrArg (fun F => ((F.hom (Finsupp.single σ (MonoidAlgebra.single 1 1)) : Fu D U ρ').1 z)) key

end nat
end ArtinGaloisProofs.CochainModelStabilisers
