import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ChevalleyEilenbergFormula
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def ChevalleyEilenbergSqZeroLinear : Prop := ∀ {L W : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W]
  (b : L →ₗ[ℂ] L →ₗ[ℂ] L) (a : L →ₗ[ℂ] W →ₗ[ℂ] W), (∀ X Y, b X Y = -b Y X) →
  (∀ X Y Z, b (b X Y) Z + b (b Y Z) X + b (b Z X) Y = 0) →
  (∀ X Y w, a X (a Y w) - a Y (a X w) = a (b X Y) w) →
  ∀ k (ω : L [⋀^Fin k]→ₗ[ℂ] W) (η : L [⋀^Fin (k + 1)]→ₗ[ℂ] W),
    (∀ X, η X = chevalleyEilenbergValue (fun X Y => b X Y) (fun X => a X) k ω X) →
    ∀ X, chevalleyEilenbergValue (fun X Y => b X Y) (fun X => a X) (k + 1) η X = 0
def LieDerivativeLinearCommutator : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (F : RamanujanSelberg.G D.K D.N → ℂ), IsSmoothAtInfinity₂ D j F →
  ∀ Z Z' : ComplexLieAlgebraCoordinates D, IsSmoothAtInfinity₂ D j (dC D j F Z) ∧ (∀ x, dC D j F (Z + Z') x = dC D j F Z x + dC D j F Z' x) ∧
    (∀ (c : ℂ) x, dC D j F (c • Z) x = c * dC D j F Z x) ∧
    ∀ x, dC D j (dC D j F Z') Z x - dC D j (dC D j F Z) Z' x = dC D j F (complexLieBracket D Z Z') x
def DerivedRepBilinearBracket : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V),
  IsArchimedeanExtension D j σ ρi →
  (∀ (Z : ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V), ∃ ℓ' : Module.Dual ℂ V, ∀ v, dRho D ρi Z v ℓ = ℓ' v) ∧
  (∀ (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ ℓ' : Module.Dual ℂ V), dRho D ρi Z v (ℓ + ℓ') = dRho D ρi Z v ℓ + dRho D ρi Z v ℓ') ∧
  (∀ (Z : ComplexLieAlgebraCoordinates D) (v : V) (c : ℂ) (ℓ : Module.Dual ℂ V), dRho D ρi Z v (c • ℓ) = c * dRho D ρi Z v ℓ) ∧
  (∀ (Z Z' : ComplexLieAlgebraCoordinates D) (v : V) (ℓ : Module.Dual ℂ V), dRho D ρi (Z + Z') v ℓ = dRho D ρi Z v ℓ + dRho D ρi Z' v ℓ) ∧
  (∀ (Z : ComplexLieAlgebraCoordinates D) (c : ℂ) (v : V) (ℓ : Module.Dual ℂ V), dRho D ρi (c • Z) v ℓ = c * dRho D ρi Z v ℓ) ∧
  ∀ (Z Z' : ComplexLieAlgebraCoordinates D) (ℓ ℓZ ℓZ' : Module.Dual ℂ V), (∀ v, dRho D ρi Z v ℓ = ℓZ v) → (∀ v, dRho D ρi Z' v ℓ = ℓZ' v) →
    ∀ v, dRho D ρi Z' v ℓZ - dRho D ρi Z v ℓZ' = dRho D ρi (complexLieBracket D Z Z') v ℓ
def DeRhamSqZeroOfLinearBracket : Prop := LieDerivativeLinearCommutator → DerivedRepBilinearBracket → ChevalleyEilenbergSqZeroLinear → DeRhamSqZero
end ArtinGalois.HarmonicFormComparison
