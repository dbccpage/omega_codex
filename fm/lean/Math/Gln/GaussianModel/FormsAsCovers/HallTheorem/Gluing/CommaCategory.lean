import Gln.GaussianModel.Ramanujan.LengthCategory.Product
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Preadditive.Comma

namespace FormsAsCovers.Hall.Glue

open CategoryTheory Limits

variable {A C : Type*} [Category A] [Abelian A] [Category C] [Abelian C] (R : A ⥤ C) [PreservesFiniteLimits R]

instance instPreservesFiniteLimitsCommaIdFst : PreservesFiniteLimits (Comma.fst (𝟭 C) R) := ⟨fun _ _ _ => ⟨fun {F} =>
  preservesLimit_of_preserves_limit_cone (Comma.coneOfPreservesIsLimit F (limit.isLimit _) (limit.isLimit _)) (limit.isLimit _)⟩⟩

instance instPreservesFiniteLimitsCommaIdSnd : PreservesFiniteLimits (Comma.snd (𝟭 C) R) := ⟨fun _ _ _ => ⟨fun {F} =>
  preservesLimit_of_preserves_limit_cone (Comma.coneOfPreservesIsLimit F (limit.isLimit _) (limit.isLimit _)) (limit.isLimit _)⟩⟩

instance instPreservesFiniteColimitsCommaIdFst : PreservesFiniteColimits (Comma.fst (𝟭 C) R) := ⟨fun _ _ _ => inferInstance⟩

instance instPreservesFiniteColimitsCommaIdSnd : PreservesFiniteColimits (Comma.snd (𝟭 C) R) := ⟨fun _ _ _ => inferInstance⟩

variable [R.Additive]

noncomputable instance instAbelianCommaId : Abelian (Comma (𝟭 C) R) :=
  haveI {X Y : Comma (𝟭 C) R} (f : X ⟶ Y) : IsIso (Abelian.coimageImageComparison f) := by
    have : IsIso (Abelian.coimageImageComparison f).left :=
      ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (Abelian.PreservesCoimageImageComparison.iso (Comma.fst (𝟭 C) R) f)).2 (inferInstanceAs (IsIso _))
    have : IsIso (Abelian.coimageImageComparison f).right :=
      ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (Abelian.PreservesCoimageImageComparison.iso (Comma.snd (𝟭 C) R) f)).2 (inferInstanceAs (IsIso _))
    exact (Comma.isoMk (asIso (Abelian.coimageImageComparison f).left) (asIso (Abelian.coimageImageComparison f).right)
      (Abelian.coimageImageComparison f).w).isIso_hom
  { toPreadditive := inferInstance, __ := Abelian.ofCoimageImageComparisonIsIso }

variable {K : Type*} [Semiring K] [Linear K A] [Linear K C] [R.Linear K] {R} {X Y : Comma (𝟭 C) R}

scoped instance commaSMul : SMul K (X ⟶ Y) := ⟨fun k f => ⟨k • f.left, k • f.right, by
  have : f.left ≫ Y.hom = X.hom ≫ R.map f.right := f.w
  exact (Linear.smul_comp _ _ _ k f.left Y.hom).trans (by rw [this, Functor.map_smul, Linear.comp_smul])⟩⟩

scoped instance instLinearCommaId : Linear K (Comma (𝟭 C) R) where
  homModule X Y := Function.Injective.module K ((Comma.fst _ R).mapAddHom.prod (Comma.snd _ R).mapAddHom)
    (fun _ _ h => Comma.hom_ext _ _ congr($h.1) congr($h.2)) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Comma.hom_ext _ _ (Linear.smul_comp ..) (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Comma.hom_ext _ _ (Linear.comp_smul ..) (Linear.comp_smul ..)

scoped instance instLinearCommaIdSnd : (Comma.snd (𝟭 C) R).Linear K := ⟨fun _ _ => rfl⟩

end FormsAsCovers.Hall.Glue
