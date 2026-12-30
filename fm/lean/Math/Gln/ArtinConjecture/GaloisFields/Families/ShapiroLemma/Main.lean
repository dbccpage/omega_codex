import Gln.ArtinConjecture.GaloisFields.Families.ShapiroLemma.HomotopyEquivalence
import Gln.ArtinConjecture.GaloisFields.Families.ShapiroLemma.BiproductDecomposition
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShapiroCochainLevel
open ArtinGalois.Fam CategoryTheory CategoryTheory.Limits

abbrev HomotopyQuotientFunctor (R : Type) [CommRing R] := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℕ)
abbrev HomotopyCochainsFunctor (R G : Type) [CommRing R] [Group G] := groupCohomology.cochainsFunctor R G ⋙ HomotopyQuotientFunctor R

theorem shapiro_cochains_homotopyEquiv {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) (r : ℕ) (g : Fin r → FiniteAdelicGL₁₁ D)
    {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)
    (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
    (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j) :
    Nonempty (HomotopyEquiv (LevelCochainComplex₃ D U ρ)
      (∐ fun i : Fin r => groupCohomology.inhomogeneousCochains (Rep.of (stabRep D U ρ (g i))))) := by
  let Cf : Fin r → CochainComplex (ModuleCat R) ℕ := fun i =>
    groupCohomology.inhomogeneousCochains (Rep.of (stabRep D U ρ (g i)))
  have : HasBiproduct Cf := HasBiproduct.of_hasCoproduct Cf
  let Z : Fin r → HomotopyCategory (ModuleCat R) (ComplexShape.up ℕ) := fun i => (HomotopyQuotientFunctor R).obj (Cf i)
  let e : ∀ i, (HomotopyCochainsFunctor R (GL (Fin D.N) D.K)).obj
      (Rep.coind (arithmeticStabiliser D U (g i)).subtype (Rep.of (stabRep D U ρ (g i)))) ≅ Z i :=
    fun i => HomotopyCategory.isoOfHomotopyEquiv (shapiroHomotopyEquiv (arithmeticStabiliser D U (g i)) (Rep.of (stabRep D U ρ (g i))))
  let b1 : Bicone Z :=
    { pt := (HomotopyCochainsFunctor R (GL (Fin D.N) D.K)).obj (Rep.of (EquivariantFunctionsRep D U ρ))
      π := fun i => (HomotopyCochainsFunctor R _).map (piMap ρ g i) ≫ (e i).hom
      ι := fun i => (e i).inv ≫ (HomotopyCochainsFunctor R _).map (iotaMap ρ g hcov hdis i)
      ι_π := fun i j => by
        split_ifs with h
        · subst h
          rw [Category.assoc, ← Category.assoc ((HomotopyCochainsFunctor R _).map _), ← Functor.map_comp, iota_pi_self,
            CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, eqToHom_refl]
        · rw [Category.assoc, ← Category.assoc ((HomotopyCochainsFunctor R _).map _), ← Functor.map_comp, iota_pi_ne ρ g hcov hdis h,
            Functor.map_zero, zero_comp, comp_zero] }
  have t1 : ∑ i, b1.π i ≫ b1.ι i = 𝟙 b1.pt := by
    show ∑ i, ((HomotopyCochainsFunctor R _).map (piMap ρ g i) ≫ (e i).hom) ≫ ((e i).inv ≫ (HomotopyCochainsFunctor R _).map (iotaMap ρ g hcov hdis i)) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_sum, total_pi_iota,
      CategoryTheory.Functor.map_id]
    rfl
  let b2 : Bicone Z := (HomotopyQuotientFunctor R).mapBicone (biproduct.bicone Cf)
  have t2 : ∑ i, b2.π i ≫ b2.ι i = 𝟙 b2.pt := by
    show ∑ i, (HomotopyQuotientFunctor R).map (biproduct.π Cf i) ≫ (HomotopyQuotientFunctor R).map (biproduct.ι Cf i) = _
    simp only [← Functor.map_comp, ← Functor.map_sum, biproduct.total, CategoryTheory.Functor.map_id]
    rfl
  let iso : b1.pt ≅ b2.pt :=
    (isBilimitOfTotal b1 t1).isLimit.conePointUniqueUpToIso (isBilimitOfTotal b2 t2).isLimit
  exact ⟨(HomotopyCategory.homotopyEquivOfIso (C := LevelCochainComplex₃ D U ρ) (D := ⨁ Cf) iso).trans
    (HomotopyEquiv.ofIso (biproduct.isoCoproduct Cf))⟩

end ArtinGaloisProofs.ShapiroCochainLevel

theorem ArtinGalois.Fam.shapiroStabiliserDecomposition_holds : ArtinGalois.Fam.ShapiroStabiliserDecomposition := by
  unfold ArtinGalois.Fam.ShapiroStabiliserDecomposition
  intro B D U r g R M _ _ _ ρ hcov hdis
  exact ArtinGaloisProofs.ShapiroCochainLevel.shapiro_cochains_homotopyEquiv D U r g ρ hcov hdis
