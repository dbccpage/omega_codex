import Mathlib
set_option autoImplicit false
open CategoryTheory

namespace ArtinGaloisProofs.ResCorCochainOperators

variable {G : Type} [Group G] {R R' : Type} [CommRing R] [CommRing R'] (φ : R' →+* R)

noncomputable abbrev rsC : CochainComplex (ModuleCat R) ℕ ⥤ CochainComplex (ModuleCat R') ℕ :=
  (ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℕ)

structure SemilinearUp (A : Rep R G) (B : Rep R' G) where
  f : A →+ B
  sm : ∀ (r : R') (x : A), f (φ r • x) = r • f x
  eq : ∀ g (x : A), f (A.ρ g x) = B.ρ g (f x)

structure SemilinearDown (B : Rep R' G) (A : Rep R G) where
  f : B →+ A
  sm : ∀ (r : R') (x : B), f (r • x) = φ r • f x
  eq : ∀ g (x : B), f (B.ρ g x) = A.ρ g (f x)

variable {φ}

lemma SemilinearUp.neg_pow {A : Rep R G} {B : Rep R' G} (L : SemilinearUp φ A B) (m : ℕ) (x : A) :
    L.f ((-1 : R) ^ m • x) = (-1 : R') ^ m • L.f x := by
  rw [← L.sm]; simp

lemma SemilinearDown.neg_pow {A : Rep R G} {B : Rep R' G} (L : SemilinearDown φ B A) (m : ℕ) (x : B) :
    L.f ((-1 : R') ^ m • x) = (-1 : R) ^ m • L.f x := by
  rw [L.sm]; simp

noncomputable def chU {A : Rep R G} {B : Rep R' G} (L : SemilinearUp φ A B) :
    (rsC φ).obj (groupCohomology.inhomogeneousCochains A) ⟶ groupCohomology.inhomogeneousCochains B where
  f i := ModuleCat.ofHom (X := ((rsC φ).obj (groupCohomology.inhomogeneousCochains A)).X i)
    (Y := (groupCohomology.inhomogeneousCochains B).X i)
    { toFun := fun x => (show (Fin i → G) → B from fun g => L.f ((show (Fin i → G) → A from x) g))
      map_add' := fun x y => funext fun g => L.f.map_add _ _
      map_smul' := fun r x => funext fun g => L.sm r _ }
  comm' i j hij := by
    subst hij
    ext x g
    change ((groupCohomology.inhomogeneousCochains B).d i (i + 1)).hom (fun g => L.f (x g)) g =
      L.f (((groupCohomology.inhomogeneousCochains A).d i (i + 1)).hom x g)
    simp only [CochainComplex.of.d, dite_true]
    erw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply]
    simp [map_sum, L.eq, L.neg_pow]

noncomputable def chD {A : Rep R G} {B : Rep R' G} (L : SemilinearDown φ B A) :
    groupCohomology.inhomogeneousCochains B ⟶ (rsC φ).obj (groupCohomology.inhomogeneousCochains A) where
  f i := ModuleCat.ofHom (Y := ((rsC φ).obj (groupCohomology.inhomogeneousCochains A)).X i)
    (X := (groupCohomology.inhomogeneousCochains B).X i)
    { toFun := fun x => (show (Fin i → G) → A from fun g => L.f ((show (Fin i → G) → B from x) g))
      map_add' := fun x y => funext fun g => L.f.map_add _ _
      map_smul' := fun r x => funext fun g => L.sm r _ }
  comm' i j hij := by
    subst hij
    ext x
    funext g
    change ((groupCohomology.inhomogeneousCochains A).d i (i + 1)).hom (fun g => L.f (x g)) g =
      L.f (((groupCohomology.inhomogeneousCochains B).d i (i + 1)).hom x g)
    simp [inhomogeneousCochains.d_hom_apply, CochainComplex.of.d, map_sum, L.eq, L.neg_pow]


lemma semilinearDownCochains_comm_cochainsMap {A A' : Rep R G} {B B' : Rep R' G} (L : SemilinearDown φ B A) (L' : SemilinearDown φ B' A') (f : G →* G)
    (ψA : Rep.res f A ⟶ A') (ψB : Rep.res f B ⟶ B')
    (h : ∀ x : B, ψA.hom.toLinearMap (L.f x) = L'.f (ψB.hom.toLinearMap x)) :
    chD L ≫ (rsC φ).map (groupCohomology.cochainsMap f ψA) = groupCohomology.cochainsMap f ψB ≫ chD L' := by
  ext i x
  funext g
  exact h _

lemma semilinearUpCochains_comm_cochainsMap {A A' : Rep R G} {B B' : Rep R' G} (L : SemilinearUp φ A B) (L' : SemilinearUp φ A' B') (f : G →* G)
    (ψA : Rep.res f A ⟶ A') (ψB : Rep.res f B ⟶ B')
    (h : ∀ x : A, ψB.hom.toLinearMap (L.f x) = L'.f (ψA.hom.toLinearMap x)) :
    chU L ≫ groupCohomology.cochainsMap f ψB = (rsC φ).map (groupCohomology.cochainsMap f ψA) ≫ chU L' := by
  ext i x g
  exact h _

lemma cochainDown_comp_cochainUp {A : Rep R G} {B : Rep R' G} (L : SemilinearDown φ B A) (L' : SemilinearUp φ A B) (ψ : B ⟶ B)
    (h : ∀ x : B, ψ.hom.toLinearMap x = L'.f (L.f x)) :
    chD L ≫ chU L' = (groupCohomology.cochainsFunctor R' G).map ψ := by
  ext i x g
  exact (h _).symm

end ArtinGaloisProofs.ResCorCochainOperators
