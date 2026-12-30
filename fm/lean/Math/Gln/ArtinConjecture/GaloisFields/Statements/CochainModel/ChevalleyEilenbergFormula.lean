import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ChevalleyEilenbergDifferential
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def abstractChevalleyEilenbergPairTerm {L W : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W] (b : L → L → L) :
    (k : ℕ) → (L [⋀^Fin k]→ₗ[ℂ] W) → (Fin (k + 1) → L) → W
  | 0, _, _ => 0
  | k' + 1, ω, X => ∑ i : Fin (k' + 2), ∑ m : Fin (k' + 2), if i < m then
      ((-1 : ℂ) ^ ((i : ℕ) + (m : ℕ))) • ω (Fin.cons (b (X i) (X m))
        (Fin.removeNth ⟨(m : ℕ) - 1, by have := m.isLt; omega⟩ (Fin.removeNth i X))) else 0
def chevalleyEilenbergValue {L W : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W] (b : L → L → L)
    (a : L → W →ₗ[ℂ] W) (k : ℕ) (ω : L [⋀^Fin k]→ₗ[ℂ] W) (X : Fin (k + 1) → L) : W :=
  (∑ i : Fin (k + 1), ((-1 : ℂ) ^ (i : ℕ)) • a (X i) (ω (Fin.removeNth i X))) + abstractChevalleyEilenbergPairTerm b k ω X
def ChevalleyEilenbergSqZero : Prop := ∀ {L W : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup W] [Module ℂ W]
  (b : L → L → L) (a : L → W →ₗ[ℂ] W), (∀ X Y, b X Y = -b Y X) →
  (∀ X Y Z, b (b X Y) Z + b (b Y Z) X + b (b Z X) Y = 0) →
  (∀ X Y w, a X (a Y w) - a Y (a X w) = a (b X Y) w) →
  ∀ k (ω : L [⋀^Fin k]→ₗ[ℂ] W) (η : L [⋀^Fin (k + 1)]→ₗ[ℂ] W), (∀ X, η X = chevalleyEilenbergValue b a k ω X) →
    ∀ X, chevalleyEilenbergValue b a (k + 1) η X = 0
def LieDerivativeCommutator : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (F : RamanujanSelberg.G D.K D.N → ℂ), IsSmoothAtInfinity₂ D j F →
  ∀ Z Z' : ComplexLieAlgebraCoordinates D, IsSmoothAtInfinity₂ D j (dC D j F Z) ∧
    ∀ x, dC D j (dC D j F Z') Z x - dC D j (dC D j F Z) Z' x = dC D j F (complexLieBracket D Z Z') x
def DerivedRepBracket : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V),
  IsArchimedeanExtension D j σ ρi →
  (∀ (Z : ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V), ∃ ℓ' : Module.Dual ℂ V, ∀ v, dRho D ρi Z v ℓ = ℓ' v) ∧
  (∀ (Z : ComplexLieAlgebraCoordinates D) (v : V) (ℓ ℓ' : Module.Dual ℂ V), dRho D ρi Z v (ℓ + ℓ') = dRho D ρi Z v ℓ + dRho D ρi Z v ℓ') ∧
  (∀ (Z : ComplexLieAlgebraCoordinates D) (v : V) (c : ℂ) (ℓ : Module.Dual ℂ V), dRho D ρi Z v (c • ℓ) = c * dRho D ρi Z v ℓ) ∧
  ∀ (Z Z' : ComplexLieAlgebraCoordinates D) (ℓ ℓZ ℓZ' : Module.Dual ℂ V), (∀ v, dRho D ρi Z v ℓ = ℓZ v) → (∀ v, dRho D ρi Z' v ℓ = ℓZ' v) →
    ∀ v, dRho D ρi Z' v ℓZ - dRho D ρi Z v ℓZ' = dRho D ρi (complexLieBracket D Z Z') v ℓ
def DeRhamSqZeroOfBracket : Prop := LieDerivativeCommutator → DerivedRepBracket → ChevalleyEilenbergSqZero → DeRhamSqZero
end ArtinGalois.HarmonicFormComparison
