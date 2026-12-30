import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.AutomorphicDefs
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter Matrix ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ finitePlaceInclusion₂ cpt)
open Z.K (cob)
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {δ H : Type} [Fintype δ] [DecidableEq δ] [AddCommGroup H] [Module ℂ H]

def right : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) (AdelicCochain K N ℂ δ) where
  toFun x := ⟨⟨fun η t a => η t (a * x), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := LinearMap.ext fun η => funext₂ fun t a => congrArg (η t) (mul_one a)
  map_mul' x y := LinearMap.ext fun η => funext₂ fun t a => congrArg (η t) (mul_assoc a x y).symm

def rows (V : GL (Fin N) K →* Matrix δ δ ℂ) : Representation ℂ (GL (Fin N) K) (δ → ℂ) where
  toFun γ := (V γ⁻¹).vecMulLinear
  map_one' := LinearMap.ext fun x => by simp
  map_mul' _ _ := LinearMap.ext fun x => by simp

def Small (V : GL (Fin N) K →* Matrix δ δ ℂ) (E : RamanujanSelberg.Pl K → Polynomial ℂ) (ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) H) : Prop :=
  ∀ W : Subgroup (FiniteAdelicGeneralLinear₂ K N), IsOpen (W : Set (FiniteAdelicGeneralLinear₂ K N)) → ∃ U ≤ W, IsNeat U ∧ ∀ r : MonoidAlgebra ℂ (FiniteAdelicGeneralLinear₂ K N),
    (∀ (M : Type) [AddCommGroup M] [Module ℂ M] (π : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) M) y, (∀ u ∈ U, π u y = y) →
      ∀ u ∈ U, π u (π.asAlgebraHom r y) = π.asAlgebraHom r y) →
    ∃ cl : AdelicCochain K N ℂ δ →ₗ[ℂ] H, cl '' {η | IsClass (IsComplexCochain V U) E η} = {x | ∀ u ∈ U, ρ u x = x} ∧ ∀ η, IsClass (IsComplexCochain V U) E η →
      (cl η = 0 ↔ Exact (IsComplexCochain V U) η) ∧ cl (right.asAlgebraHom r η) = ρ.asAlgebraHom r (cl η)

end ArtinSoluble.X.CuspidalCohomology
