import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.CochainGaloisStability
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

section
variable {B : Base} (D : Datum B)
theorem galoisTransport_apply_comp {V : Type} [AddCommGroup V] [Module ℂ V] (i : ℕ) (gK : D.K →+* D.K)
    (Ahi : RamanujanSelberg.G D.K D.N →* RamanujanSelberg.G D.K D.N) (J : V →ₗ[ℂ] V) (ω : Alt D V i) (X : Fin i → ComplexLieAlgebraCoordinates D) (x : RamanujanSelberg.G D.K D.N) :
    GaloisActionOnCochains D i gK Ahi J ω X x = J (ω (fun m ι => X m (ι.comp gK)) (Ahi x)) := rfl

theorem mem_coch (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V) (U : Subgroup (FiniteAdelicGL₁₁ D)) (φ : RamanujanSelberg.G D.K D.N → ℂ) (i : ℕ)
    (ω : Alt D V i) : ω ∈ Coch D j ρi U φ i ↔
    ((∀ X : Fin i → ComplexLieAlgebraCoordinates D, (∃ m, ∀ ι, X m (cj D ι) = X m ι) → ω X = 0) ∧
    (∀ X (ℓ : Module.Dual ℂ V), (fun x => ℓ (ω X x)) ∈ SatakeSpan φ) ∧
    (∀ X, ∀ u ∈ U, ∀ h x, IsFinPartA D u h → ω X (x * h) = ω X x) ∧
    (∀ k, InUnitaryCompactSubgroup D k → ∀ h, IsInfK D j k h → ∀ X x, ω (fun m => ad D k (X m)) x = ρi k (ω X (x * h)))) := Iff.rfl
end

end ArtinGaloisProofs.CochainGaloisStability
