import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.StabilizerComplexes
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits groupCohomology
namespace ArtinGaloisProofs.ShapiroLemma
open ArtinGalois.Fam ArtinGaloisProofs.ShapiroCochainLevel

lemma sum_f' {R : Type} [CommRing R] {r : ℕ} {C C' : CochainComplex (ModuleCat R) ℕ} (f : Fin r → (C ⟶ C'))
    (q : ℕ) : (∑ i, f i).f q = ∑ i, (f i).f q :=
  Functor.map_sum (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℕ) q) f Finset.univ

section main
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)} {r : ℕ} (g : Fin r → FiniteAdelicGL₁₁ D)
  (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
  (hdis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j)
variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (ρ : Representation R U M)

lemma b_eval (q : ℕ) (y : (LevelCochainComplex₃ D U ρ).X q) (i : Fin r) (σ : Fin q → arithmeticStabiliser D U (g i)) :
    ((bT g R M ρ).f q).hom y i σ =
      ((y (fun k => (σ k : GL (Fin D.N) D.K)) : Fu D U ρ) : FiniteAdelicGL₁₁ D → M) ((iK D 1)⁻¹ * g i) := rfl

lemma a_eval (q : ℕ) (x : (PiCochainComplex (Kf g R M ρ)).X q) (σ : Fin q → GL (Fin D.N) D.K) (j : Fin r)
    (γ : GL (Fin D.N) D.K) (u : U) :
    ((((aT g hcov hdis R M ρ).f q).hom x σ : Fu D U ρ) : FiniteAdelicGL₁₁ D → M) (iK D γ * g j * u) =
      ρ u⁻¹ (toH (stabRep D U ρ (g j)) (x j)
        (fun k => sec (arithmeticStabiliser D U (g j)) (γ⁻¹ * Fin.partialProd σ k))) := by
  have e1 : ((aT g hcov hdis R M ρ).f q).hom x = ∑ i, ((iC g hcov hdis R M ρ i).f q).hom
      (((aC (arithmeticStabiliser D U (g i)) (stabRep D U ρ (g i))).f q).hom (x i)) := by
    rw [aT, sum_f', ModuleCat.hom_sum, LinearMap.sum_apply]
    rfl
  rw [e1, Finset.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  have e2 : ∀ i, ((((iC g hcov hdis R M ρ i).f q).hom
      (((aC (arithmeticStabiliser D U (g i)) (stabRep D U ρ (g i))).f q).hom (x i)) σ : Fu D U ρ) : FiniteAdelicGL₁₁ D → M) (iK D γ * g j * u) =
      iotaFun ρ g hcov i (aL (arithmeticStabiliser D U (g i)) (stabRep D U ρ (g i)) q (x i) σ) (iK D γ * g j * u) := fun i => rfl
  simp only [e2, iota_eval ρ g hcov hdis, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

end main
end ArtinGaloisProofs.ShapiroLemma
