import Gln.ArtinConjecture.GaloisFields.Families.CochainModel.FrobeniusReciprocity
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
open scoped Classical
namespace ArtinGaloisProofs.CochainModelStabilisers
open ArtinGalois.Fam IntegralDuality IntegralDuality.FreeResolutionFromExactness IntegralDuality.IntegralCochainIdentification ArtinGaloisProofs.HomComplexBarResolution ArtinGaloisProofs.ShapiroCochainLevel

section FrobeniusReciprocityComplex₂
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)
variable {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)
variable (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)

def frobeniusReciprocityEquiv (P : Rep ℤ (GL (Fin D.N) D.K)) :
    (Phi (EquivariantFunctionsRep D U ρ)).obj (Opposite.op P) ≃ₗ[R]
      (∀ i, (Phi (stabRep D U ρ (g i))).obj (Opposite.op (Rep.res (arithmeticStabiliser D U (g i)).subtype P))) where
  toFun f := frobeniusReciprocityMap ρ g f
  invFun ψ := frobInv ρ g hcov hdis ψ
  left_inv f := frobeniusReciprocityMap_leftInverse ρ g hcov hdis f
  right_inv ψ := frobeniusReciprocityMap_rightInverse ρ g hcov hdis ψ
  map_add' f f' := funext fun i => Rep.hom_ext (DFunLike.ext _ _ fun x => rfl)
  map_smul' c f := funext fun i => Rep.hom_ext (DFunLike.ext _ _ fun x => rfl)

abbrev resBar (i : Fin r) : ChainComplex (Rep ℤ (arithmeticStabiliser D U (g i))) ℕ :=
  ((Rep.resFunctor (arithmeticStabiliser D U (g i)).subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (Rep.barComplex ℤ (GL (Fin D.N) D.K))

def frobeniusReciprocityComplexIso : cx (EquivariantFunctionsRep D U ρ) (Rep.barComplex ℤ (GL (Fin D.N) D.K)) ≅
    piCochainComplex₂ (fun i => cx (stabRep D U ρ (g i)) (resBar (U := U) g i)) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (frobeniusReciprocityEquiv ρ g hcov hdis ((Rep.barComplex ℤ (GL (Fin D.N) D.K)).X q)).toModuleIso)
    (fun p q _ => ModuleCat.hom_ext (LinearMap.ext fun f => funext fun i =>
      Rep.hom_ext (DFunLike.ext _ _ fun x => rfl)))

end FrobeniusReciprocityComplex₂

section cmp
variable {G : Type} [Group G] (S : Subgroup G)

def trivRes : Rep.trivial ℤ S ℤ ≅ Rep.res S.subtype (Rep.trivial ℤ G ℤ) where
  hom := Rep.ofHom ⟨LinearMap.id, fun _ => LinearMap.ext fun _ => rfl⟩
  inv := Rep.ofHom ⟨LinearMap.id, fun _ => LinearMap.ext fun _ => rfl⟩
  hom_inv_id := Rep.hom_ext (DFunLike.ext _ _ fun _ => rfl)
  inv_hom_id := Rep.hom_ext (DFunLike.ext _ _ fun _ => rfl)

def barComparisonHomotopyEquiv (Fr : FiniteFreeGroupRingResolution S PUnit) : HomotopyEquiv (freeResolutionComplex Fr)
    (((Rep.resFunctor S.subtype).mapHomologicalComplex (ComplexShape.down ℕ)).obj (Rep.barComplex ℤ G)) where
  hom := ProjectiveResolution.lift ((trivialTensorUnitIso (Γ := S)).hom ≫ (trivRes S).hom) (permutationProjectiveResolution Fr)
    ((Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution ℤ G))
  inv := ProjectiveResolution.lift ((trivRes S).inv ≫ (trivialTensorUnitIso (Γ := S)).inv)
    ((Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution ℤ G)) (permutationProjectiveResolution Fr)
  homotopyHomInvId := (ProjectiveResolution.liftCompHomotopy _ _ _
      ((Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution ℤ G)) _).symm.trans <| by
    have h := ProjectiveResolution.liftIdHomotopy _ (permutationProjectiveResolution Fr)
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    exact h
  homotopyInvHomId := (ProjectiveResolution.liftCompHomotopy _ _ _ (permutationProjectiveResolution Fr) _).symm.trans <| by
    have h := ProjectiveResolution.liftIdHomotopy _
      ((Rep.resFunctor S.subtype).mapProjectiveResolution (Rep.barResolution ℤ G))
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    exact h

end cmp

section chain
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)}
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)
variable {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)
variable (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)
  (Fr : ∀ i, FiniteFreeGroupRingResolution (arithmeticStabiliser D U (g i)) PUnit)

def cochainStabiliserHomotopyEquiv : HomotopyEquiv (LevelCochainComplex₃ D U ρ) (piCochainComplex₂ (fun i => cx (stabRep D U ρ (g i)) (freeResolutionComplex (Fr i)))) :=
  (HomotopyEquiv.ofIso ((barIso (EquivariantFunctionsRep D U ρ)) ≪≫ frobeniusReciprocityComplexIso ρ g hcov hdis)).trans
    (piHomotopyEquiv fun i => cochainHomotopyEquivOfChain (stabRep D U ρ (g i)) (barComparisonHomotopyEquiv (arithmeticStabiliser D U (g i)) (Fr i)))

end chain

end ArtinGaloisProofs.CochainModelStabilisers
