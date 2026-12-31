import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexCone
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.EfAuto.S1SharpP
open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex

theorem lift_comm {A κ : Type} [CommRing A] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear A 𝒞] {X Y : 𝒞}
    (f : X ⟶ Y) (a : FreeAlgebra A κ →ₐ[A] End X) (b : FreeAlgebra A κ →ₐ[A] End Y)
    (h : ∀ k, a (FreeAlgebra.ι A k) ≫ f = f ≫ b (FreeAlgebra.ι A k)) (T : FreeAlgebra A κ) : a T ≫ f = f ≫ b T := by
  refine FreeAlgebra.induction A κ ?_ h ?_ ?_ T
  · intro r
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    show (r • 𝟙 X) ≫ f = f ≫ (r • 𝟙 Y)
    simp
  · intro T T' hT hT'
    rw [map_mul, map_mul, End.mul_def, End.mul_def, Category.assoc, hT, ← Category.assoc, hT', Category.assoc]
  · intro T T' hT hT'
    rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, hT, hT']

variable {A : Type} [CommRing A]

def shiftAlg (X : ArtinAllFields.OperatorCalculus.Cx A) : End X →ₐ[A] End ((CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).obj X) where
  toFun f := (CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).map f
  map_one' := (CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).map_id X
  map_mul' f g := by rw [End.mul_def, End.mul_def]; exact (CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).map_comp g f
  map_zero' := Functor.map_zero _ _ _
  map_add' f g := Functor.map_add _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    show (CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).map (r • 𝟙 X) = r • 𝟙 _
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]

theorem shift_kill {X : ArtinAllFields.OperatorCalculus.Cx A} (f : X ⟶ X) (n : ℤ) (h : homologyMap f (n + 1) = 0) :
    homologyMap ((CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).map f) n = 0 := by
  let e := (homologyFunctor (ModuleCat.{0} A) (ComplexShape.up ℤ) 0).shiftIso (1 : ℤ) n (n + 1) (add_comm _ _)
  have h' : ((homologyFunctor (ModuleCat.{0} A) (ComplexShape.up ℤ) 0).shift (n + 1)).map f = 0 := h
  have w := e.hom.naturality f
  rw [h', Limits.comp_zero] at w
  have w' := (cancel_mono (e.hom.app X)).1 (w.trans Limits.zero_comp.symm)
  exact w'

theorem hcomp {X Y Z : ArtinAllFields.OperatorCalculus.Cx A} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) (v : X.homology n) :
    (homologyMap g n).hom ((homologyMap f n).hom v) = (homologyMap (f ≫ g) n).hom v := by
  rw [homologyMap_comp]; rfl

theorem absent_cone {𝕋 K : Type} [Mul 𝕋] [MonoidWithZero K] [NoZeroDivisors K] {X : ArtinAllFields.OperatorCalculus.Cx A} (u : X ⟶ X)
    (a : 𝕋 → End X) (b : 𝕋 → End (mappingCone u)) (θ : 𝕋 → K)
    (hb : ∀ T T', b (T * T') = b T' ≫ b T) (hθ : ∀ T T', θ (T * T') = θ T * θ T')
    (h₂ : ∀ T, a T ≫ mappingCone.inr u = mappingCone.inr u ≫ b T)
    (h₃ : ∀ T, b T ≫ (mappingCone.triangle u).mor₃ =
      (mappingCone.triangle u).mor₃ ≫ (CategoryTheory.shiftFunctor (ArtinAllFields.OperatorCalculus.Cx A) (1 : ℤ)).map (a T))
    (h : ArtinAllFieldsProofs.EfAuto.Absent X a θ) : ArtinAllFieldsProofs.EfAuto.Absent (mappingCone u) b θ := by
  intro n
  obtain ⟨T₁, t₁, k₁⟩ := h n
  obtain ⟨T₂, t₂, k₂⟩ := h (n + 1)
  refine ⟨T₁ * T₂, by rw [hθ]; exact mul_ne_zero t₁ t₂, ?_⟩
  have ex := ((shortExact_of_degreewise_shortExact _ fun i =>
    (mappingCone.triangleRotateShortComplexSplitting u i).shortExact).homology_exact₂ n).moduleCat_range_eq_ker
  have s₂ := shift_kill (a T₂) n k₂
  rw [hb]
  ext z
  have ex' : (homologyMap (mappingCone.inr u) n).hom.range = (homologyMap (mappingCone.triangle u).mor₃ n).hom.ker := ex
  have m0 : (homologyMap (mappingCone.triangle u).mor₃ n).hom ((homologyMap (b T₂) n).hom z) = 0 := by
    erw [hcomp, h₃, ← hcomp, s₂]
    rfl
  have m := LinearMap.mem_ker.2 m0
  rw [← ex'] at m
  obtain ⟨v, hv⟩ := m
  rw [← hcomp, ← hv]
  change (homologyMap (b T₁) n).hom ((homologyMap (mappingCone.inr u) n).hom v) = 0
  rw [hcomp, ← h₂, ← hcomp, k₁]; simp

theorem absent_iso {𝕋 K : Type} [Zero K] {X Y : ArtinAllFields.OperatorCalculus.Cx A} (e : X ≅ Y) (a : 𝕋 → End X) (b : 𝕋 → End Y) (θ : 𝕋 → K)
    (h : ∀ T, a T ≫ e.hom = e.hom ≫ b T) (hY : ArtinAllFieldsProofs.EfAuto.Absent Y b θ) : ArtinAllFieldsProofs.EfAuto.Absent X a θ := by
  intro n
  obtain ⟨T, t, k⟩ := hY n
  refine ⟨T, t, ?_⟩
  have q : a T = e.hom ≫ b T ≫ e.inv := by rw [← Category.assoc, ← h T, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [q, homologyMap_comp, homologyMap_comp, k, Limits.zero_comp, Limits.comp_zero]

open ArtinAllFields.EF.Sh

def ops {ι κ : Type} {Z : Kos ι (ModuleCat.{0} A)} (g : κ → (Z ⟶ Z)) : κ → End Z.C := fun k => (g k).1

theorem absent_cones {ι κ K : Type} [MonoidWithZero K] [NoZeroDivisors K] (θ : FreeAlgebra A κ → K)
    (hθ : ∀ T T', θ (T * T') = θ T * θ T') (l : List ι) : ∀ (Z : Kos ι (ModuleCat.{0} A)) (g : κ → (Z ⟶ Z)),
    ArtinAllFieldsProofs.EfAuto.Absent Z.C (FreeAlgebra.lift A (ops g)) θ →
    ArtinAllFieldsProofs.EfAuto.Absent ((Kos.cones l).obj Z).C (FreeAlgebra.lift A (ops fun k => (Kos.cones l).map (g k))) θ := by
  induction l with
  | nil => intro Z g h; exact h
  | cons j l ih =>
    intro Z g h
    have h' := ih Z g h
    let Z' := (Kos.cones l).obj Z
    let g' : κ → (Z' ⟶ Z') := fun k => (Kos.cones l).map (g k)
    change ArtinAllFieldsProofs.EfAuto.Absent (mappingCone (Z'.U j))
      (FreeAlgebra.lift A (ops fun k => (Kos.cone j).map (g' k))) θ
    refine absent_cone (Z'.U j) _ _ θ (fun T T' => by rw [map_mul]; rfl) hθ ?_ ?_ h'
    · refine lift_comm _ _ _ fun k => ?_
      have c := (mappingCone.triangleMap _ _ _ _ ((g' k).2 j)).comm₂
      rw [mappingCone.triangleMap_hom₂, mappingCone.triangleMap_hom₃, mappingCone.triangle_mor₂] at c
      erw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      exact c.symm
    · intro T
      refine lift_comm (b := (shiftAlg Z'.C).comp (FreeAlgebra.lift A (ops g'))) _ _ (fun k => ?_) T
      have c := (mappingCone.triangleMap _ _ _ _ ((g' k).2 j)).comm₃
      rw [mappingCone.triangleMap_hom₁, mappingCone.triangleMap_hom₃] at c
      rw [AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
      erw [FreeAlgebra.lift_ι_apply]
      exact c.symm

end ArtinAllFieldsProofs.EfAuto.S1SharpP
