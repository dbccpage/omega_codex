import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
set_option autoImplicit false
open CategoryTheory
noncomputable section
namespace ArtinGaloisProofs.CoefficientTransportComplex
open groupCohomology

section gen
variable {k₁ k₂ : Type} [CommRing k₁] [CommRing k₂] (τ : k₁ →+* k₂) {G : Type} [Group G]
  {A₁ : Rep.{0} k₁ G} {A₂ : Rep.{0} k₂ G} (f : A₁ →ₛₗ[τ] A₂)

def cochainPostcomp (n : ℕ) : ((Fin n → G) → A₁) →ₛₗ[τ] ((Fin n → G) → A₂) where
  toFun c := fun g => f (c g)
  map_add' a b := by funext g; exact map_add f _ _
  map_smul' r a := by funext g; exact map_smulₛₗ f _ _

lemma cochainPostcomp_apply₂ (n : ℕ) (c : (Fin n → G) → A₁) (g : Fin n → G) : cochainPostcomp τ f n c g = f (c g) := rfl

lemma cmap_injective_of_injective (hf : Function.Injective f) (n : ℕ) : Function.Injective (cochainPostcomp τ f n) := by
  intro a b h
  funext g
  exact hf (congrFun h g)

lemma cmap_surjective_of_surjective (hf : Function.Surjective f) (n : ℕ) : Function.Surjective (cochainPostcomp τ f n) := by
  intro b
  refine ⟨fun g => Function.surjInv hf (b g), ?_⟩
  funext g
  exact Function.surjInv_eq hf (b g)

variable (hρ : ∀ (g : G) (a : A₁), f (A₁.ρ g a) = A₂.ρ g (f a))
include hρ

lemma inhomogeneousCochains_d_cmap_succ (n : ℕ) (x : (Fin n → G) → A₁) :
    (inhomogeneousCochains.d A₂ n).hom (cochainPostcomp τ f n x) = cochainPostcomp τ f (n + 1) ((inhomogeneousCochains.d A₁ n).hom x) := by
  funext g
  simp only [inhomogeneousCochains.d_hom_apply, cochainPostcomp_apply₂, map_add, map_sum, map_smulₛₗ, hρ,
    map_pow, map_neg, map_one]

lemma inhomogeneousCochains_d_cmap (i j : ℕ) (x : (Fin i → G) → A₁) :
    ((inhomogeneousCochains A₂).d i j).hom (cochainPostcomp τ f i x) = cochainPostcomp τ f j (((inhomogeneousCochains A₁).d i j).hom x) := by
  by_cases h : i + 1 = j
  · subst h
    simp only [CochainComplex.of_d]
    exact inhomogeneousCochains_d_cmap_succ τ f hρ i x
  · rw [(inhomogeneousCochains A₂).shape i j (by simpa using h),
      (inhomogeneousCochains A₁).shape i j (by simpa using h)]
    simp
end gen

section hom
variable {k₁ k₂ : Type} [CommRing k₁] [CommRing k₂] (τ : k₁ →+* k₂) {G : Type} [Group G]
  {A₁ : Rep.{0} k₁ G} {A₂ : Rep.{0} k₂ G} (f : A₁ →ₛₗ[τ] A₂)
  (hρ : ∀ (g : G) (a : A₁), f (A₁.ρ g a) = A₂.ρ g (f a))

def cocyclePostcomp (n : ℕ) : LinearMap.ker ((inhomogeneousCochains A₁).sc n).g.hom →ₛₗ[τ]
    LinearMap.ker ((inhomogeneousCochains A₂).sc n).g.hom :=
  LinearMap.codRestrict _ ((cochainPostcomp τ f n).comp (Submodule.subtype _)) (fun c => by
    have h1 := inhomogeneousCochains_d_cmap τ f hρ n ((ComplexShape.up ℕ).next n) c.1
    have h2 : ((inhomogeneousCochains A₁).d n ((ComplexShape.up ℕ).next n)).hom c.1 = 0 := c.2
    rw [h2, map_zero] at h1
    exact h1)

lemma kmap_coe_eq_cmap (n : ℕ) (c : LinearMap.ker ((inhomogeneousCochains A₁).sc n).g.hom) :
    (cocyclePostcomp τ f hρ n c).1 = cochainPostcomp τ f n c.1 := rfl

def concreteCohomologyMap (n : ℕ) : ((inhomogeneousCochains A₁).sc n).moduleCatLeftHomologyData.H →ₛₗ[τ]
    ((inhomogeneousCochains A₂).sc n).moduleCatLeftHomologyData.H :=
  Submodule.mapQ _ _ (cocyclePostcomp τ f hρ n) (by
    rintro _ ⟨y, rfl⟩
    refine ⟨cochainPostcomp τ f _ y, Subtype.ext ?_⟩
    exact inhomogeneousCochains_d_cmap τ f hρ _ n y)

def E (n : ℕ) : groupCohomology A₁ n →ₛₗ[τ] groupCohomology A₂ n :=
  (((inhomogeneousCochains A₂).sc n).moduleCatHomologyIso.inv.hom).comp
    ((concreteCohomologyMap τ f hρ n).comp (((inhomogeneousCochains A₁).sc n).moduleCatHomologyIso.hom.hom))

lemma E_pi (n : ℕ) (c : cocycles A₁ n) : ∃ c' : cocycles A₂ n,
    iCocycles A₂ n c' = cochainPostcomp τ f n (iCocycles A₁ n c) ∧ E τ f hρ n (π A₁ n c) = π A₂ n c' := by
  refine ⟨((inhomogeneousCochains A₂).sc n).moduleCatCyclesIso.inv
    (cocyclePostcomp τ f hρ n (((inhomogeneousCochains A₁).sc n).moduleCatCyclesIso.hom c)), ?_, ?_⟩
  · have h1 := ShortComplex.moduleCatCyclesIso_inv_iCycles_apply ((inhomogeneousCochains A₂).sc n)
      (cocyclePostcomp τ f hρ n (((inhomogeneousCochains A₁).sc n).moduleCatCyclesIso.hom c))
    have h2 := ShortComplex.moduleCatCyclesIso_hom_i_apply ((inhomogeneousCochains A₁).sc n) c
    refine h1.trans ?_
    exact congrArg (cochainPostcomp τ f n) h2
  · have h3 := ShortComplex.π_moduleCatCyclesIso_hom_apply ((inhomogeneousCochains A₁).sc n) c
    have h4 := ShortComplex.moduleCatCyclesIso_inv_π_apply ((inhomogeneousCochains A₂).sc n)
      (cocyclePostcomp τ f hρ n (((inhomogeneousCochains A₁).sc n).moduleCatCyclesIso.hom c))
    refine Eq.trans ?_ h4.symm
    have h5 : concreteCohomologyMap τ f hρ n ((((inhomogeneousCochains A₁).sc n).moduleCatHomologyIso.hom.hom)
        (((inhomogeneousCochains A₁).sc n).homologyπ c)) =
        (((inhomogeneousCochains A₂).sc n).moduleCatLeftHomologyData.π.hom)
        (cocyclePostcomp τ f hρ n (((inhomogeneousCochains A₁).sc n).moduleCatCyclesIso.hom c)) := by
      erw [h3]
      rfl
    exact congrArg (((inhomogeneousCochains A₂).sc n).moduleCatHomologyIso.inv.hom) h5

lemma qmap_injective_of_bijective (hi : Function.Injective f) (hs : Function.Surjective f) (n : ℕ) :
    Function.Injective (concreteCohomologyMap τ f hρ n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H x =>
  have hx' : Submodule.Quotient.mk (cocyclePostcomp τ f hρ n x) =
      (0 : LinearMap.ker ((inhomogeneousCochains A₂).sc n).g.hom ⧸
        LinearMap.range ((inhomogeneousCochains A₂).sc n).moduleCatToCycles) := hx
  rw [Submodule.Quotient.mk_eq_zero] at hx'
  obtain ⟨y, hy⟩ := hx'
  obtain ⟨y', rfl⟩ := cmap_surjective_of_surjective τ f hs _ y
  have hv := congrArg Subtype.val hy
  have hd := inhomogeneousCochains_d_cmap τ f hρ _ n y'
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y', Subtype.ext (cmap_injective_of_injective τ f hi n (hd.symm.trans hv))⟩

lemma E_injective (hi : Function.Injective f) (hs : Function.Surjective f) (n : ℕ) :
    Function.Injective (E τ f hρ n) := by
  intro a b h
  have hinj2 := (ModuleCat.mono_iff_injective (((inhomogeneousCochains A₂).sc n).moduleCatHomologyIso.inv)).1
    inferInstance
  have hinj1 := (ModuleCat.mono_iff_injective (((inhomogeneousCochains A₁).sc n).moduleCatHomologyIso.hom)).1
    inferInstance
  have h' : (((inhomogeneousCochains A₂).sc n).moduleCatHomologyIso.inv.hom) (concreteCohomologyMap τ f hρ n
      ((((inhomogeneousCochains A₁).sc n).moduleCatHomologyIso.hom.hom) a)) =
      (((inhomogeneousCochains A₂).sc n).moduleCatHomologyIso.inv.hom) (concreteCohomologyMap τ f hρ n
      ((((inhomogeneousCochains A₁).sc n).moduleCatHomologyIso.hom.hom) b)) := h
  exact hinj1 (qmap_injective_of_bijective τ f hρ hi hs n (hinj2 h'))

lemma E_nat (n : ℕ) (φ₁ : A₁ ⟶ A₁) (φ₂ : A₂ ⟶ A₂) (hφ : ∀ a, φ₂.hom (f a) = f (φ₁.hom a))
    (z : groupCohomology A₁ n) :
    ((groupCohomology.functor k₂ G n).map φ₂).hom (E τ f hρ n z) =
      E τ f hρ n (((groupCohomology.functor k₁ G n).map φ₁).hom z) := by
  induction z using groupCohomology_induction_on with
  | h c =>
  obtain ⟨c', hc', he⟩ := E_pi τ f hρ n c
  obtain ⟨c'', hc'', he'⟩ := E_pi τ f hρ n (cocyclesMap (MonoidHom.id G) φ₁ n c)
  simp only [groupCohomology.functor_map]
  erw [he, groupCohomology.π_map_apply, groupCohomology.π_map_apply, he']
  congr 1
  apply (ModuleCat.mono_iff_injective (iCocycles A₂ n)).1 inferInstance
  have i1 := congrArg (fun m : cocycles A₂ n ⟶ (inhomogeneousCochains A₂).X n => m.hom c')
    (HomologicalComplex.cyclesMap_i (cochainsMap (MonoidHom.id G) φ₂) n)
  have i2 := congrArg (fun m : cocycles A₁ n ⟶ (inhomogeneousCochains A₁).X n => m.hom c)
    (HomologicalComplex.cyclesMap_i (cochainsMap (MonoidHom.id G) φ₁) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, cochainsMap_id_f_hom_eq_compLeft] at i1 i2
  erw [hc'', i1, i2, hc']
  funext g
  exact hφ _
end hom
end ArtinGaloisProofs.CoefficientTransportComplex
