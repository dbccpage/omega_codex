import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.ProductComplex
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits groupCohomology
namespace ArtinGaloisProofs.ShapiroLemma
open ArtinGalois.Fam ArtinGaloisProofs.ShapiroCochainLevel

section main
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)} {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)
  (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)
variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)

abbrev Kf : Fin r → CochainComplex (ModuleCat R) ℕ :=
  fun i => inhomogeneousCochains (Rep.of (stabRep D U ρ (g i)))

abbrev CGi (i : Fin r) : CochainComplex (ModuleCat R) ℕ :=
  inhomogeneousCochains (Rep.coind (arithmeticStabiliser D U (g i)).subtype (Rep.of (stabRep D U ρ (g i))))

def iC (i : Fin r) : CGi g R M ρ i ⟶ LevelCochainComplex₃ D U ρ :=
  (cochainsFunctor R (GL (Fin D.N) D.K)).map (iotaMap ρ g hcov hdis i)

def doubleCosetCochainRestriction (i : Fin r) : LevelCochainComplex₃ D U ρ ⟶ CGi g R M ρ i :=
  (cochainsFunctor R (GL (Fin D.N) D.K)).map (piMap ρ g i)

lemma iC_comp_pC_self_eq_id (i : Fin r) : iC g hcov hdis R M ρ i ≫ doubleCosetCochainRestriction g R M ρ i = 𝟙 _ :=
  ((cochainsFunctor R (GL (Fin D.N) D.K)).map_comp _ _).symm.trans (by
    rw [iota_pi_self]; exact (cochainsFunctor R (GL (Fin D.N) D.K)).map_id _)

lemma iC_comp_pC_eq_zero_of_ne {i j : Fin r} (h : i ≠ j) : iC g hcov hdis R M ρ i ≫ doubleCosetCochainRestriction g R M ρ j = 0 :=
  ((cochainsFunctor R (GL (Fin D.N) D.K)).map_comp _ _).symm.trans (by
    rw [iota_pi_ne ρ g hcov hdis h]; exact Functor.map_zero _ _ _)

lemma sum_proj_comp_incl_eq_id : ∑ i, doubleCosetCochainRestriction g R M ρ i ≫ iC g hcov hdis R M ρ i = 𝟙 _ := by
  have e1 : ∑ i, doubleCosetCochainRestriction g R M ρ i ≫ iC g hcov hdis R M ρ i =
      (cochainsFunctor R (GL (Fin D.N) D.K)).map (∑ i, piMap ρ g i ≫ iotaMap ρ g hcov hdis i) := by
    rw [Functor.map_sum]
    exact Finset.sum_congr rfl fun i _ => ((cochainsFunctor R (GL (Fin D.N) D.K)).map_comp _ _).symm
  rw [e1, total_pi_iota]
  exact (cochainsFunctor R (GL (Fin D.N) D.K)).map_id _

def aT : PiCochainComplex (Kf g R M ρ) ⟶ LevelCochainComplex₃ D U ρ :=
  ∑ i, projP (Kf g R M ρ) i ≫ aC (arithmeticStabiliser D U (g i)) (stabRep D U ρ (g i)) ≫
    iC g hcov hdis R M ρ i

def bT : LevelCochainComplex₃ D U ρ ⟶ PiCochainComplex (Kf g R M ρ) :=
  piCochainLift (Kf g R M ρ) fun i =>
    doubleCosetCochainRestriction g R M ρ i ≫ bC (arithmeticStabiliser D U (g i)) (stabRep D U ρ (g i))

lemma stabilizerSection_comp_restriction_eq_id : aT g hcov hdis R M ρ ≫ bT g R M ρ = 𝟙 _ := by
  apply hom_ext_P
  intro j
  rw [Category.assoc, bT, piCochainLift_comp_proj, Category.id_comp, aT, Preadditive.sum_comp,
    Finset.sum_eq_single j]
  · simp only [Category.assoc]
    rw [← Category.assoc (iC g hcov hdis R M ρ j), iC_comp_pC_self_eq_id, Category.id_comp, shapiroSection_comp_shapiroRestriction, Category.comp_id]
  · intro i _ hij
    simp only [Category.assoc]
    rw [← Category.assoc (iC g hcov hdis R M ρ i), iC_comp_pC_eq_zero_of_ne g hcov hdis R M ρ hij, zero_comp, comp_zero,
      comp_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma quotient_map_bT_comp_aT_eq_id : (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℕ)).map (bT g R M ρ ≫ aT g hcov hdis R M ρ) =
    𝟙 _ := by
  rw [aT, Preadditive.comp_sum]
  simp only [bT, ← Category.assoc, piCochainLift_comp_proj]
  rw [Functor.map_sum]
  have e : ∀ i, (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℕ)).map
      (((doubleCosetCochainRestriction g R M ρ i ≫ bC (arithmeticStabiliser D U (g i)) (stabRep D U ρ (g i))) ≫
        aC (arithmeticStabiliser D U (g i)) (stabRep D U ρ (g i))) ≫ iC g hcov hdis R M ρ i) =
      (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℕ)).map (doubleCosetCochainRestriction g R M ρ i ≫ iC g hcov hdis R M ρ i) := by
    intro i
    have hQ := HomotopyCategory.eq_of_homotopy _ _ (restrictionSectionHomotopy (arithmeticStabiliser D U (g i)) (stabRep D U ρ (g i)))
    calc _ = (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℕ)).map (doubleCosetCochainRestriction g R M ρ i) ≫
          (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℕ)).map
            (bC (arithmeticStabiliser D U (g i)) (stabRep D U ρ (g i)) ≫ aC (arithmeticStabiliser D U (g i)) (stabRep D U ρ (g i))) ≫
          (HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℕ)).map (iC g hcov hdis R M ρ i) := by
          simp only [Functor.map_comp, Category.assoc]
      _ = _ := by
          rw [← hQ, CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_comp]
  simp only [e]
  rw [← Functor.map_sum, sum_proj_comp_incl_eq_id, CategoryTheory.Functor.map_id]

end main
end ArtinGaloisProofs.ShapiroLemma
