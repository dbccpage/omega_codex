import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GradedMapsSemilinearFunctor
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
open ArtinAllFields.EF.Sh (onComplexes)

variable {A A' : Type} [CommRing A] [CommRing A'] (G : ModuleCat.{0} A ⥤ ModuleCat.{0} A') [G.Additive]

def fh {M N : ModuleCat.{0} A} : (M →ₗ[A] N) →+ (G.obj M →ₗ[A'] G.obj N) where
  toFun a := (G.map (ModuleCat.ofHom a)).hom
  map_zero' := by
    rw [show ModuleCat.ofHom (0 : M →ₗ[A] N) = 0 from rfl, G.map_zero]; rfl
  map_add' a b := by
    rw [show ModuleCat.ofHom (a + b) = ModuleCat.ofHom a + ModuleCat.ofHom b from rfl, G.map_add]; rfl

theorem semilinearFunctor_fh_comp {M N P : ModuleCat.{0} A} (a : N →ₗ[A] P) (b : M →ₗ[A] N) :
    fh G (a ∘ₗ b) = fh G a ∘ₗ fh G b :=
  congrArg ModuleCat.Hom.hom (G.map_comp (ModuleCat.ofHom b) (ModuleCat.ofHom a))

variable {X Y Z : ArtinAllFields.CyclicPatchedModules.Cx A} {n : ℤ}

def fm : Mat X Y →+ Mat ((onComplexes G).obj X) ((onComplexes G).obj Y) where
  toFun := functorGradedMap G
  map_zero' := funext fun i => funext fun j => (fh G).map_zero
  map_add' u v := funext fun i => funext fun j => (fh G).map_add (u i j) (v i j)

theorem functorGradedMap_apply (u : Mat X Y) (i j : ℤ) : functorGradedMap G u i j = fh G (u i j) := rfl
theorem functorGradedMap_sub (u v : Mat X Y) : functorGradedMap G (u - v) = functorGradedMap G u - functorGradedMap G v := map_sub (fm G) u v
theorem functorGradedMap_zsmul (a : ℤ) (u : Mat X Y) : functorGradedMap G (a • u) = a • functorGradedMap G u := map_zsmul (fm G) a u
theorem functorGradedMap_units_zsmul (a : ℤˣ) (u : Mat X Y) : functorGradedMap G (a • u) = a • functorGradedMap G u := functorGradedMap_zsmul G (a : ℤ) u
theorem functorGradedMap_sum {α : Type} (s : Finset α) (u : α → Mat X Y) : functorGradedMap G (∑ a ∈ s, u a) = ∑ a ∈ s, functorGradedMap G (u a) :=
  map_sum (fm G) u s
theorem functorGradedMap_comp (v : Mat Y Z) (u : Mat X Y) : functorGradedMap G (v ∘[n] u) = functorGradedMap G v ∘[n] functorGradedMap G u :=
  funext fun _ => funext fun _ => semilinearFunctor_fh_comp G _ _
theorem functorGradedMap_dif : functorGradedMap G (dif X) = dif ((onComplexes G).obj X) := rfl
theorem functorGradedMap_mat (u : X ⟶ Y) : functorGradedMap G (mat u) = mat ((onComplexes G).map u) := by
  funext i j
  rcases eq_or_ne i j with rfl | h
  · rw [functorGradedMap_apply, mat_same, mat_same]; rfl
  · rw [functorGradedMap_apply, mat_ne u h, mat_ne _ h, map_zero]
theorem functorGradedMap_sum_fun {α : Type} (s : ℤ → Finset α) (u : α → Mat X Y) :
    functorGradedMap G (fun i => ∑ a ∈ s i, u a i) = fun i => ∑ a ∈ s i, functorGradedMap G (u a) i := by
  funext i j
  simp only [functorGradedMap_apply, Finset.sum_apply, map_sum]
theorem functorGradedMap_comm (u : Mat X Y) : functorGradedMap G (ArtinAllFields.CyclicPatchedModules.comm n u) = ArtinAllFields.CyclicPatchedModules.comm n (functorGradedMap G u) := by
  simp only [ArtinAllFields.CyclicPatchedModules.comm, functorGradedMap_sub, functorGradedMap_units_zsmul, functorGradedMap_comp, functorGradedMap_dif]
theorem functorGradedMap_word {r : ℕ} (κ : Cap r → Mat X X) (η : List (Cap r)) :
    functorGradedMap G (word κ η) = word (fun c => functorGradedMap G (κ c)) η := by
  induction η with
  | nil => simp only [word]; rw [functorGradedMap_mat, CategoryTheory.Functor.map_id]
  | cons c η ih => simp only [word]; rw [functorGradedMap_comp, ih]

variable {G} {f : A →+* A'} (lin : ∀ {M N : ModuleCat A} (a : A) (u : M ⟶ N), G.map (a • u) = f a • G.map u)
include lin

theorem functorMap_smul₂ {M N : ModuleCat.{0} A} (a : A) (u : M →ₗ[A] N) : fh G (a • u) = f a • fh G u :=
  congrArg ModuleCat.Hom.hom (lin a (ModuleCat.ofHom u))
theorem functorGradedMap_smul (a : A) (u : Mat X Y) : functorGradedMap G (a • u) = f a • functorGradedMap G u :=
  funext fun i => funext fun j => functorMap_smul₂ lin a (u i j)
theorem functorGradedMap_units_smul (a : Aˣ) (u : Mat X Y) : functorGradedMap G (a • u) = Units.map f.toMonoidHom a • functorGradedMap G u :=
  functorGradedMap_smul lin (a : A) u
theorem complexFunctor_map_smul (a : A) (u : X ⟶ Y) : (onComplexes G).map (a • u) = f a • (onComplexes G).map u := by
  ext1 i; exact lin a (u.f i)

variable {𝔟 : Ideal A} {𝔟' : Ideal A'} (le : 𝔟 ≤ 𝔟'.comap f)
include le

theorem fh_mem_smul_top {M N : ModuleCat.{0} A} {u : M →ₗ[A] N} (h : u ∈ 𝔟 • (⊤ : Submodule A (M →ₗ[A] N))) :
    fh G u ∈ 𝔟' • (⊤ : Submodule A' (G.obj M →ₗ[A'] G.obj N)) := by
  induction h using Submodule.smul_induction_on' with
  | smul a ha v hv => rw [functorMap_smul₂ lin]; exact Submodule.smul_mem_smul (le ha) trivial
  | add v hv w hw p q => rw [map_add]; exact add_mem p q

theorem isCh_functorGradedMap {u : Mat X Y} (h : IsChainMapMod 𝔟 n u) : IsChainMapMod 𝔟' n (functorGradedMap G u) := fun i j e => by
  rw [← functorGradedMap_comm]; exact fh_mem_smul_top lin le (h i j e)

theorem null_functorGradedMap {u : Mat X Y} (h : Null 𝔟 n u) : Null 𝔟' n (functorGradedMap G u) := fun i j e => by
  obtain ⟨a, b, hab⟩ := h i j e
  refine ⟨fh G a, fh G b, ?_⟩
  have := fh_mem_smul_top lin le hab
  rw [map_sub, map_sub, semilinearFunctor_fh_comp, semilinearFunctor_fh_comp] at this
  exact this

theorem inter_map {u : Mat X Y} {a : X ⟶ X} {b : Y ⟶ Y} (h : Inter 𝔟 n u a b) :
    Inter 𝔟' n (functorGradedMap G u) ((onComplexes G).map a) ((onComplexes G).map b) := by
  have := null_functorGradedMap lin le h
  rw [functorGradedMap_sub, functorGradedMap_comp, functorGradedMap_comp, functorGradedMap_mat, functorGradedMap_mat] at this
  exact this

end ArtinAllFieldsProofs.GradedMapsSemilinearFunctor
