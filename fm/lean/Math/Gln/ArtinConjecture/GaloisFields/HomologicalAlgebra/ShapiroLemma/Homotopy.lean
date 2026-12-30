import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.ChainMaps
set_option autoImplicit false
noncomputable section
open CategoryTheory groupCohomology
namespace ArtinGaloisProofs.ShapiroLemma

section core
variable {k G M : Type} [CommRing k] [Group G] (S : Subgroup G) [AddCommGroup M] [Module k M]
  (A : Representation k S M)

def hh (i j : ℕ) (hji : (ComplexShape.up ℕ).Rel j i) :
    (inhomogeneousCochains (Rep.coind S.subtype (Rep.of A))).X i ⟶
      (inhomogeneousCochains (Rep.coind S.subtype (Rep.of A))).X j :=
  eqToHom (congrArg (inhomogeneousCochains (Rep.coind S.subtype (Rep.of A))).X hji.symm) ≫
    ModuleCat.ofHom (PrismHomotopyLinearMap S A j)

lemma coindHomogeneousCochain_d {n : ℕ} (c : (Fin n → G) → CoinducedModule S A) :
    coindHomogeneousCochain S A ((inhomogeneousCochains.d (Rep.coind S.subtype (Rep.of A)) n).hom c) = dH (coindHomogeneousCochain S A c) :=
  funext (coindHomogeneousCochain_d_apply S A c)

lemma coindHomogeneousCochain_prismHomotopy {n : ℕ} (c : (Fin (n + 1) → G) → CoinducedModule S A) :
    coindHomogeneousCochain S A (PrismHomotopyLinearMap S A n c) = hP (CosetSectionComposite S) (coindHomogeneousCochain S A c) :=
  funext (coindHomogeneousCochain_prismHomotopy_apply S A c)

lemma sub_ab_apply (i : ℕ) (c : (Fin i → G) → CoinducedModule S A) :
    ((𝟙 (inhomogeneousCochains (Rep.coind S.subtype (Rep.of A))) - bC S A ≫ aC S A).f i).hom c =
      c - aL S A i (bL S A i c) := rfl

lemma key_eq : 𝟙 (inhomogeneousCochains (Rep.coind S.subtype (Rep.of A))) - bC S A ≫ aC S A =
    Homotopy.nullHomotopicMap' (hh S A) := by
  ext i : 1
  rcases i with _ | n
  · rw [Homotopy.nullHomotopicMap'_f_of_not_rel_right (k₁ := 0) (k₀ := 1) (show (ComplexShape.up ℕ).Rel 0 1 from rfl)
      (by intro l hl; simp [ComplexShape.up_Rel] at hl)]
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    rw [sub_ab_apply, inhomogeneousCochains.d_def]
    simp only [hh, eqToHom_refl, Category.id_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    apply eq_of_coindHomogeneousCochain_eq
    intro z
    rw [coindHomogeneousCochain_sub, coindHomogeneousCochain_shapiroSection, toHomogeneous_shapiroRestriction, coindHomogeneousCochain_prismHomotopy_apply, coindHomogeneousCochain_d, homotopy_zero]
    rfl
  · rw [Homotopy.nullHomotopicMap'_f (k₂ := n) (k₁ := n + 1) (k₀ := n + 2) rfl rfl]
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    rw [sub_ab_apply, inhomogeneousCochains.d_def, inhomogeneousCochains.d_def]
    simp only [hh, eqToHom_refl, Category.id_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      ModuleCat.hom_add, LinearMap.add_apply]
    apply eq_of_coindHomogeneousCochain_eq
    intro z
    rw [coindHomogeneousCochain_sub, coindHomogeneousCochain_shapiroSection, toHomogeneous_shapiroRestriction, coindHomogeneousCochain_add, coindHomogeneousCochain_prismHomotopy_apply, coindHomogeneousCochain_d, coindHomogeneousCochain_d, coindHomogeneousCochain_prismHomotopy]
    rw [add_comm (hP (CosetSectionComposite S) (dH (coindHomogeneousCochain S A c)) z)]
    exact (prism (CosetSectionComposite S) n (coindHomogeneousCochain S A c) z).symm

def restrictionSectionHomotopy : Homotopy (𝟙 (inhomogeneousCochains (Rep.coind S.subtype (Rep.of A)))) (bC S A ≫ aC S A) :=
  Homotopy.equivSubZero.symm ((Homotopy.ofEq (key_eq S A)).trans (Homotopy.nullHomotopy' _))

end core
end ArtinGaloisProofs.ShapiroLemma
