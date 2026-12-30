import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.Shapiro
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NaturalModelProductMap
open ArtinGalois.Fam
open DworkFamily.St (Ql)

def piMap {R : Type} [CommRing R] {r : ℕ} {K L : Fin r → CochainComplex (ModuleCat R) ℕ} (h : ∀ i, K i ⟶ L i) :
    PiCochainComplex K ⟶ PiCochainComplex L where
  f q := ModuleCat.ofHom (LinearMap.pi fun i => ((h i).f q).hom ∘ₗ LinearMap.proj i)
  comm' p q _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    show ((L i).d p q).hom (((h i).f p).hom (y i)) = ((h i).f q).hom (((K i).d p q).hom (y i))
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      (h i).comm]

theorem piMap_apply {R : Type} [CommRing R] {r : ℕ} {K L : Fin r → CochainComplex (ModuleCat R) ℕ}
    (h : ∀ i, K i ⟶ L i) (q : ℕ) (y : (PiCochainComplex K).X q) (i : Fin r) :
    ((piMap h).f q).hom y i = ((h i).f q).hom (y i) := rfl

def piIso {R : Type} [CommRing R] {r : ℕ} {K L : Fin r → CochainComplex (ModuleCat R) ℕ} (h : ∀ i, K i ≅ L i) :
    PiCochainComplex K ≅ PiCochainComplex L where
  hom := piMap fun i => (h i).hom
  inv := piMap fun i => (h i).inv
  hom_inv_id := by
    refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    show ((h i).inv.f q).hom (((h i).hom.f q).hom (y i)) = y i
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, Iso.hom_inv_id]
    rfl
  inv_hom_id := by
    refine HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext (LinearMap.ext fun y => funext fun i => ?_)
    show ((h i).hom.f q).hom (((h i).inv.f q).hom (y i)) = y i
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f, Iso.inv_hom_id]
    rfl

def cochIso {R M N Γ : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ρ : Representation R Γ M) (τ : Representation R Γ N) (e : M ≃ₗ[R] N) (he : ∀ γ x, e (ρ γ x) = τ γ (e x)) :
    groupCohomology.inhomogeneousCochains (Rep.of ρ) ≅ groupCohomology.inhomogeneousCochains (Rep.of τ) :=
  (groupCohomology.cochainsFunctor R Γ).mapIso
    (Rep.mkIso (Representation.Equiv.mk e (fun γ => LinearMap.ext fun x => he γ x)))

theorem cochIso_hom {R M N Γ : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (ρ : Representation R Γ M) (τ : Representation R Γ N) (e : M ≃ₗ[R] N)
    (he : ∀ γ x, e (ρ γ x) = τ γ (e x)) (q : ℕ) (x : (Fin q → Γ) → M) (σ : Fin q → Γ) :
    (((cochIso ρ τ e he).hom.f q).hom x σ : N) = e (x σ) := rfl

theorem cochIso_inv {R M N Γ : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (ρ : Representation R Γ M) (τ : Representation R Γ N) (e : M ≃ₗ[R] N)
    (he : ∀ γ x, e (ρ γ x) = τ γ (e x)) (q : ℕ) (x : (Fin q → Γ) → N) (σ : Fin q → Γ) :
    (((cochIso ρ τ e he).inv.f q).hom x σ : M) = e.symm (x σ) := rfl

end ArtinGaloisProofs.NaturalModelProductMap
