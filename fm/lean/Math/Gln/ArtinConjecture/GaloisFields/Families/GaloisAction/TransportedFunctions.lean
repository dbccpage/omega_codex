import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorOnForms
open ArtinGalois.Fam
open CategoryTheory
variable {B : Base} (D : Datum B)
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

section core
variable {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} (T : FiniteAdelicGL₁₁ D ≃* FiniteAdelicGL₁₁ D)
  (σ : GL (Fin D.N) D.K →* GL (Fin D.N) D.K) (Q : M →ₗ[R] M)
  (hU : ∀ u ∈ U, T.symm u ∈ U)
  (hQ : ∀ v u : U, T v.1 = u.1 → ∀ x, Q (ρ v x) = ρ u (Q x))
  (hT : ∀ k, T (iK D (σ k)) = iK D k)

def phiFun (f : Fu D U ρ) : Fu D U ρ :=
  ⟨fun h => Q (f.1 (T.symm h)), by
    intro u h
    show Q (f.1 (T.symm (h * u.1))) = ρ u⁻¹ (Q (f.1 (T.symm h)))
    rw [map_mul]
    have e := f.2 ⟨T.symm u.1, hU u.1 u.2⟩ (T.symm h)
    rw [show f.1 (T.symm h * T.symm u.1) = ρ (⟨T.symm u.1, hU u.1 u.2⟩ : U)⁻¹ (f.1 (T.symm h)) from e]
    exact hQ _ _ (by simp) _⟩

def phiLin : Fu D U ρ →ₗ[R] Fu D U ρ where
  toFun := phiFun D T Q hU hQ
  map_add' _ _ := Subtype.ext (funext fun _ => map_add Q _ _)
  map_smul' r _ := Subtype.ext (funext fun _ => Q.map_smul r _)

def phiHom : Rep.res σ (FuR D U ρ) ⟶ FuR D U ρ :=
  Rep.ofHom ⟨phiLin D T Q hU hQ, fun k => LinearMap.ext fun f => Subtype.ext (funext fun h => by
    show Q (f.1 ((iK D (σ k))⁻¹ * T.symm h)) = Q (f.1 (T.symm ((iK D k)⁻¹ * h)))
    rw [map_mul, map_inv, ← hT k, MulEquiv.symm_apply_apply])⟩

theorem phiHom_apply (f : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) :
    ((phiHom D T σ Q hU hQ hT).hom.toLinearMap f).1 (T g) = Q (f.1 g) := by
  show Q (f.1 (T.symm (T g))) = Q (f.1 g)
  rw [MulEquiv.symm_apply_apply]
end core
end ArtinGaloisProofs.GaloisOperatorOnForms
