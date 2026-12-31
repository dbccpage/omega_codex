import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open CategoryTheory Simplicial
open scoped TensorProduct

variable {R : Type} [CommRing R] {ι : Type}

def tens (X : ι → SimplicialObject (ModuleCat.{0} R)) : SimplicialObject (ModuleCat.{0} R) where
  obj n := ModuleCat.of R (⨂[R] i, (X i).obj n)
  map θ := ModuleCat.ofHom (PiTensorProduct.map fun i => ((X i).map θ).hom)
  map_id n := by
    ext x
    simp only [CategoryTheory.Functor.map_id, ModuleCat.hom_id]
    rw [PiTensorProduct.map_id]
    rfl
  map_comp θ θ' := by
    ext x
    simp only [Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    rw [PiTensorProduct.map_comp]

@[simp]
theorem tens_map_tprod (X : ι → SimplicialObject (ModuleCat.{0} R)) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (x : ∀ i, (X i).obj m) :
    ((tens X).map θ).hom (⨂ₜ[R] i, x i) = ⨂ₜ[R] i, ((X i).map θ).hom (x i) := by
  exact PiTensorProduct.map_tprod _ x

def tensMap {X Y : ι → SimplicialObject (ModuleCat.{0} R)} (f : ∀ i, X i ⟶ Y i) : tens X ⟶ tens Y where
  app n := ModuleCat.ofHom (PiTensorProduct.map fun i => ((f i).app n).hom)
  naturality m n θ := by
    ext x
    simp only [tens, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    congr 2
    funext i
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, (f i).naturality]

@[simp]
theorem tensMap_app_tprod {X Y : ι → SimplicialObject (ModuleCat.{0} R)} (f : ∀ i, X i ⟶ Y i)
    (n : SimplexCategoryᵒᵖ) (x : ∀ i, (X i).obj n) :
    ((tensMap f).app n).hom (⨂ₜ[R] i, x i) = ⨂ₜ[R] i, ((f i).app n).hom (x i) := by
  exact PiTensorProduct.map_tprod _ x

theorem tens_hom_ext {X : ι → SimplicialObject (ModuleCat.{0} R)} {n : SimplexCategoryᵒᵖ} {Z : ModuleCat.{0} R}
    {a b : (tens X).obj n ⟶ Z} (h : ∀ x : ∀ i, (X i).obj n, a.hom (⨂ₜ[R] i, x i) = b.hom (⨂ₜ[R] i, x i)) :
    a = b := by
  ext1
  exact PiTensorProduct.ext (MultilinearMap.ext h)

theorem tens_ext {X : ι → SimplicialObject (ModuleCat.{0} R)} {Z : SimplicialObject (ModuleCat.{0} R)}
    {a b : tens X ⟶ Z}
    (h : ∀ n (x : ∀ i, (X i).obj n), (a.app n).hom (⨂ₜ[R] i, x i) = (b.app n).hom (⨂ₜ[R] i, x i)) : a = b := by
  ext n : 2
  exact congrArg ModuleCat.Hom.hom (tens_hom_ext (h n))

@[simp]
theorem tensMap_id (X : ι → SimplicialObject (ModuleCat.{0} R)) : tensMap (fun i => 𝟙 (X i)) = 𝟙 (tens X) := by
  apply tens_ext
  intro n x
  rw [tensMap_app_tprod]
  rfl

@[simp, reassoc]
theorem tensMap_comp {X Y Z : ι → SimplicialObject (ModuleCat.{0} R)} (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i) :
    tensMap f ≫ tensMap g = tensMap (fun i => f i ≫ g i) := by
  apply tens_ext
  intro n x
  rw [tensMap_app_tprod]
  exact (congrArg ((tensMap g).app n).hom (tensMap_app_tprod f n x)).trans (tensMap_app_tprod g n _)

end ArtinAllFieldsProofs.DoldKanSimplicialTraces
