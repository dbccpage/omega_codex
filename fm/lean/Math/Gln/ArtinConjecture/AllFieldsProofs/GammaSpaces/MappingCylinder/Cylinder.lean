import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.GammaSpaceMappingCylinder
open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory ArtinAllFields.GammaSpaceModel

section general
variable {C : Type*} [Category C] [HasBinaryCoproducts C]

theorem isPushout_inr_map {X Y : C} (f : X ⟶ Y) :
    IsPushout (coprod.inr : X ⟶ X ⨿ X) f (coprod.map (𝟙 X) f) coprod.inr := by
  refine IsPushout.of_isColimit' ⟨by simp⟩ ?_
  refine PushoutCocone.IsColimit.mk _ (fun s => coprod.desc (coprod.inl ≫ s.inl) s.inr) ?_ ?_ ?_
  · intro s
    apply coprod.hom_ext
    · simp [coprod.inl_desc]
    · simp [coprod.inr_desc, s.condition]
  · intro s
    simp [coprod.inr_desc]
  · intro s m h₁ h₂
    apply coprod.hom_ext
    · have := coprod.inl ≫= h₁
      simpa [coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc, coprod.inr_map_assoc] using this
    · simpa [coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc, coprod.inr_map_assoc] using h₂

theorem mono_desc_glue [Adhesive C] {X Y Cy Z : C} (f : X ⟶ Y) (e₀ e₁ : X ⟶ Cy) (u : Cy ⟶ Z) (j : Y ⟶ Z)
    (hp : IsPushout e₁ f u j) [Mono (coprod.desc e₀ e₁)] : Mono (coprod.desc (e₀ ≫ u) j) := by
  have hr : IsPushout (coprod.desc e₀ e₁) (coprod.map (𝟙 X) f) u (coprod.desc (e₀ ≫ u) j) := by
    refine IsPushout.of_left ?_ ?_ (isPushout_inr_map f)
    · simpa [coprod.inl_desc, coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map, coprod.inl_map_assoc, coprod.inr_map_assoc] using hp
    · apply coprod.hom_ext <;> simp [coprod.inl_desc, coprod.inr_desc, hp.w]
  exact Adhesive.mono_of_isPushout_of_mono_left hr

theorem mono_coprod_desc_of_app {J : Type*} [Category J] [HasPullbacks C] {X Y Z : J ⥤ C}
    (f : X ⟶ Z) (g : Y ⟶ Z) (h : ∀ j, Mono (coprod.desc (f.app j) (g.app j))) : Mono (coprod.desc f g) := by
  rw [NatTrans.mono_iff_mono_app]
  intro j
  let F := (evaluation J C).obj j
  have e : coprodComparison F X Y ≫ (coprod.desc f g).app j = coprod.desc (f.app j) (g.app j) := by
    apply coprod.hom_ext <;> simp [F, coprodComparison, ← NatTrans.comp_app, coprod.inl_desc, coprod.inr_desc]
  have e' : (coprod.desc f g).app j = inv (coprodComparison F X Y) ≫ coprod.desc (f.app j) (g.app j) :=
    (IsIso.eq_inv_comp _).2 e
  rw [e']
  infer_instance

end general

theorem mono_coprod_desc_types {X Y Z : Type} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ x y, f x ≠ g y) :
    Mono (coprod.desc f g) := by
  rw [mono_iff_injective]
  have hs : ∀ w : X ⨿ Y, (∃ x, w = (coprod.inl : X ⟶ X ⨿ Y) x) ∨ ∃ y, w = (coprod.inr : Y ⟶ X ⨿ Y) y := by
    intro w
    obtain ⟨t, rfl⟩ := (Types.binaryCoproductIso X Y).toEquiv.symm.surjective w
    cases t with
    | inl x => exact Or.inl ⟨x, by simp⟩
    | inr y => exact Or.inr ⟨y, by simp⟩
  intro w w' hw
  rcases hs w with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rcases hs w' with ⟨x', rfl⟩ | ⟨y', rfl⟩ <;>
    simp only [← ConcreteCategory.comp_apply, coprod.inl_desc, coprod.inr_desc] at hw
  · rw [hf hw]
  · exact absurd hw (hfg x y')
  · exact absurd hw.symm (hfg x' y)
  · rw [hg hw]

def intervalVertex (k : Fin 2) : 𝟙_ GSp ⟶ cst.obj Δ[1] where
  app n := { app _ := ↾fun _ => SSet.stdSimplex.const 1 k n, naturality _ _ _ := rfl }
  naturality n m θ := by
    ext K x
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    rfl

theorem stdSimplex_const_zero_ne_one (n : SimplexCategoryᵒᵖ) : SSet.stdSimplex.const 1 0 n ≠ SSet.stdSimplex.const 1 1 n := by
  intro h
  have := congrArg (fun s => (SSet.stdSimplex.objEquiv s).toOrderHom 0) h
  simp [SSet.stdSimplex.const] at this

def cylinderEndNatTrans (k : Fin 2) : 𝟭 GSp ⟶ tensorLeft (cst.obj Δ[1]) where
  app X := lift (toUnit X ≫ intervalVertex k) (𝟙 X)
  naturality X Y f := by
    apply CartesianMonoidalCategory.hom_ext <;> simp

variable {I : Type} [SmallCategory I]

abbrev diagramCylinder (X : I ⥤ GSp) : I ⥤ GSp := X ⋙ tensorLeft (cst.obj Δ[1])

def cylinderEnd (X : I ⥤ GSp) (k : Fin 2) : X ⟶ diagramCylinder X where
  app a := (cylinderEndNatTrans k).app (X.obj a)
  naturality _ _ f := (cylinderEndNatTrans k).naturality (X.map f)

def cylinderProjection₂ (X : I ⥤ GSp) : diagramCylinder X ⟶ X where
  app a := snd _ (X.obj a)
  naturality _ _ f := by simp

@[reassoc (attr := simp)]
theorem cylinderEnd_proj (X : I ⥤ GSp) (k : Fin 2) : cylinderEnd X k ≫ cylinderProjection₂ X = 𝟙 X := by
  ext a
  simp [cylinderEnd, cylinderProjection₂, cylinderEndNatTrans]

theorem isEqv_cylinderProjection₂ (X : I ⥤ GSp) (a : I) : IsEqv ℤ ((cylinderProjection₂ X).app a) :=
  isEqv_simplex ℤ 1 (X.obj a)

theorem cylinderEndNatTrans_apply_fst (k : Fin 2) (X : GSp) (n : SimplexCategoryᵒᵖ) (K : FinPt) (x : (X.obj n).obj K) :
    (((cylinderEndNatTrans k).app X ≫ fst _ _).app n).app K x = SSet.stdSimplex.const 1 k n := by
  simp only [cylinderEndNatTrans, lift_fst]
  rfl

theorem cylinderEndNatTrans_apply_snd (k : Fin 2) (X : GSp) (n : SimplexCategoryᵒᵖ) (K : FinPt) (x : (X.obj n).obj K) :
    (((cylinderEndNatTrans k).app X ≫ snd _ _).app n).app K x = x := by
  simp only [cylinderEndNatTrans, lift_snd]
  rfl

theorem mono_cylinderEnd_desc (X : I ⥤ GSp) : Mono (coprod.desc (cylinderEnd X 0) (cylinderEnd X 1)) := by
  refine mono_coprod_desc_of_app _ _ fun a => ?_
  refine mono_coprod_desc_of_app _ _ fun n => ?_
  refine mono_coprod_desc_of_app _ _ fun K => ?_
  have hsnd : ∀ (k : Fin 2) (x : ((X.obj a).obj n).obj K),
      (((snd (cst.obj Δ[1]) (X.obj a)).app n).app K) ((((cylinderEnd X k).app a).app n).app K x) = x := by
    intro k x
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← NatTrans.comp_app]
    exact cylinderEndNatTrans_apply_snd k (X.obj a) n K x
  have hfst : ∀ (k : Fin 2) (x : ((X.obj a).obj n).obj K),
      (((fst (cst.obj Δ[1]) (X.obj a)).app n).app K) ((((cylinderEnd X k).app a).app n).app K x) =
        SSet.stdSimplex.const 1 k n := by
    intro k x
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← NatTrans.comp_app]
    exact cylinderEndNatTrans_apply_fst k (X.obj a) n K x
  refine mono_coprod_desc_types _ _ ?_ ?_ ?_
  · intro x x' h
    rw [← hsnd 0 x, ← hsnd 0 x']
    exact congrArg _ h
  · intro x x' h
    rw [← hsnd 1 x, ← hsnd 1 x']
    exact congrArg _ h
  · intro x y h
    apply stdSimplex_const_zero_ne_one n
    rw [← hfst 0 x, ← hfst 1 y]
    exact congrArg _ h

theorem isEqv_of_retraction {A B : GSp} (i : A ⟶ B) (r : B ⟶ A) (h : i ≫ r = 𝟙 A) (hr : IsEqv ℤ r) :
    IsEqv ℤ i := by
  unfold IsEqv at hr ⊢
  have : QuasiIso ((ch ℤ).map i ≫ (ch ℤ).map r) := by
    rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]
    infer_instance
  exact quasiIso_of_comp_right _ ((ch ℤ).map r)

theorem isEqv_of_section {A B : GSp} (j : A ⟶ B) (r : B ⟶ A) (h : j ≫ r = 𝟙 A) (hj : IsEqv ℤ j) :
    IsEqv ℤ r := by
  unfold IsEqv at hj ⊢
  have : QuasiIso ((ch ℤ).map j ≫ (ch ℤ).map r) := by
    rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]
    infer_instance
  exact quasiIso_of_comp_left ((ch ℤ).map j) _

theorem exists_cylinder {X Y : I ⥤ GSp} (f : X ⟶ Y) : ∃ (Z : I ⥤ GSp) (i : X ⟶ Z) (j : Y ⟶ Z) (r : Z ⟶ Y),
    Mono (coprod.desc i j) ∧ i ≫ r = f ∧ j ≫ r = 𝟙 Y ∧ ∀ a, IsEqv ℤ (r.app a) := by
  have hp := IsPushout.of_hasPushout (cylinderEnd X 1) f
  let r : pushout (cylinderEnd X 1) f ⟶ Y :=
    pushout.desc (cylinderProjection₂ X ≫ f) (𝟙 Y) (by rw [cylinderEnd_proj_assoc, Category.comp_id])
  refine ⟨pushout (cylinderEnd X 1) f, cylinderEnd X 0 ≫ pushout.inl _ _, pushout.inr _ _, r, ?_, ?_, ?_, ?_⟩
  · have := mono_cylinderEnd_desc X
    exact mono_desc_glue f (cylinderEnd X 0) (cylinderEnd X 1) _ _ hp
  · simp only [r, Category.assoc, pushout.inl_desc, cylinderEnd_proj_assoc]
  · simp only [r, pushout.inr_desc]
  · intro a
    have hpa := hp.map ((evaluation I GSp).obj a)
    simp only [evaluation_obj_map] at hpa
    have hsplit : (cylinderEnd X 1).app a ≫ (cylinderProjection₂ X).app a = 𝟙 _ := by
      rw [← NatTrans.comp_app, cylinderEnd_proj, NatTrans.id_app]
    have : Mono ((cylinderEnd X 1).app a) := (IsSplitMono.mk' ⟨_, hsplit⟩).mono
    have he : IsEqv ℤ ((cylinderEnd X 1).app a) := isEqv_of_retraction _ _ hsplit (isEqv_cylinderProjection₂ X a)
    have hj : IsEqv ℤ ((pushout.inr (cylinderEnd X 1) f).app a) := ((isEqv_pushout ℤ hpa).1).1 he
    have hjr : (pushout.inr (cylinderEnd X 1) f).app a ≫ r.app a = 𝟙 _ := by
      rw [← NatTrans.comp_app]
      simp only [r, pushout.inr_desc, NatTrans.id_app]
    exact isEqv_of_section _ _ hjr hj

end ArtinAllFieldsProofs.GammaSpaceMappingCylinder
