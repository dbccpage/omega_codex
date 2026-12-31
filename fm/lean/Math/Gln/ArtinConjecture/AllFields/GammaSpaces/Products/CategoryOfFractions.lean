import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Prods
variable {C E E' : Type*} [Category* C] [Category* E] [Category* E'] {L : C ⥤ E} {P : C → Prop} {J : Type}

variable (L P) in
structure Brown : Prop where
  roof {X Y : C} (φ : L.obj X ⟶ L.obj Y) : ∃ (Z : C) (f : X ⟶ Z) (s : Y ⟶ Z), P Z ∧ IsIso (L.map s) ∧ φ ≫ L.map s = L.map f
  htpy {X Y : C} (f g : X ⟶ Y) : L.map f = L.map g → ∃ (A B Z : C) (i j : X ⟶ A) (r : A ⟶ B) (s : Y ⟶ Z) (h : A ⟶ Z),
    P A ∧ P B ∧ P Z ∧ IsIso (L.map r) ∧ IsIso (L.map s) ∧ i ≫ r = j ≫ r ∧ i ≫ h = f ≫ s ∧ j ≫ h = g ≫ s

theorem Brown.replace (b : Brown L fun _ => True) (T : C ⥤ C) (η : 𝟭 C ⟶ T) (hT : ∀ X, P (T.obj X))
    (hη : ∀ X, IsIso (L.map (η.app X))) : Brown L P := by
  obtain ⟨q, hq, nat⟩ : ∃ q : ∀ X, X ⟶ T.obj X, (∀ X, IsIso (L.map (q X))) ∧ ∀ {X Y} (f : X ⟶ Y), q X ≫ T.map f = f ≫ q Y :=
    ⟨η.app, hη, fun f => (η.naturality f).symm⟩
  refine ⟨fun φ => ?_, fun f g e => ?_⟩
  · obtain ⟨Z, f, s, -, _, e⟩ := b.roof φ
    exact ⟨_, f ≫ q Z, s ≫ q Z, hT Z, by rw [L.map_comp]; infer_instance, by simp [← e]⟩
  · obtain ⟨A, B, Z, i, j, r, s, h, -, -, -, _, _, e₁, e₂, e₃⟩ := b.htpy f g e
    refine ⟨_, _, _, i ≫ q A, j ≫ q A, T.map r, s ≫ q Z, T.map h, hT _, hT _, hT _, ?_, by rw [L.map_comp]; infer_instance,
      by simp [nat, reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃]⟩
    rw [← isIso_comp_left_iff (L.map (q A)), ← L.map_comp, nat, L.map_comp]
    infer_instance

theorem Brown.exists_iso [L.EssSurj] (b : Brown L P) (K : Discrete J ⥤ E) :
    ∃ Y : J → C, (∀ j, P (Y j)) ∧ Nonempty (Discrete.functor Y ⋙ L ≅ K) := by
  choose Y f s hY hs e using fun j => b.roof (𝟙 (L.obj (L.objPreimage (K.obj ⟨j⟩))))
  exact ⟨Y, hY, ⟨Discrete.natIso fun j => ((asIso (L.map (s j.as))).symm ≪≫ L.objObjPreimageIso _ :)⟩⟩

variable [HasProductsOfShape J C]

variable (L P J) in
def Homotopical : Prop := ∀ {Y Z : J → C} (s : ∀ j, Y j ⟶ Z j), (∀ j, P (Y j)) → (∀ j, P (Z j)) → (∀ j, IsIso (L.map (s j))) →
  IsIso (L.map (Limits.Pi.map s))

theorem isIso_piMap (F : C ⥤ E) {Y Z : J → C} (_ : PreservesLimit (Discrete.functor Y) F) (_ : PreservesLimit (Discrete.functor Z) F)
    (s : ∀ j, Y j ⟶ Z j) (h : ∀ j, IsIso (F.map (s j))) : IsIso (F.map (Limits.Pi.map s)) := by
  have : HasProduct fun j => F.obj (Y j) := ⟨_, isLimitOfHasProductOfPreservesLimit F Y⟩
  have : HasProduct fun j => F.obj (Z j) := ⟨_, isLimitOfHasProductOfPreservesLimit F Z⟩
  have e : F.map (Limits.Pi.map s) ≫ piComparison F Z = piComparison F Y ≫ Limits.Pi.map fun j => F.map (s j) :=
    (Limits.Pi.hom_ext _ _ fun j => by
      simp only [Category.assoc, piComparison_comp_π, Limits.Pi.map_π, piComparison_comp_π_assoc, ← F.map_comp])
  have : IsIso (Limits.Pi.map fun j => F.map (s j)) := ⟨Limits.Pi.map fun j => inv (F.map (s j)), by simp [Limits.Pi.map_comp_map]⟩
  exact .of_isIso_fac_right e

namespace Brown
variable (b : Brown L P) (w : Homotopical L P J) {X : C} {Y : J → C}
include b w

theorem map_ext (hY : ∀ j, P (Y j)) (f g : X ⟶ ∏ᶜ Y) (e : ∀ j, L.map (f ≫ Pi.π Y j) = L.map (g ≫ Pi.π Y j)) : L.map f = L.map g := by
  choose A B Z i i' r s h hA hB hZ hr hs e₁ e₂ e₃ using fun j => b.htpy _ _ (e j)
  have := w r hA hB hr
  have := w s hY hZ hs
  have k : L.map (Pi.lift i) = L.map (Pi.lift i') := by
    rw [← cancel_mono (L.map (Limits.Pi.map r)), ← L.map_comp, ← L.map_comp]
    exact congrArg _ (Limits.Pi.hom_ext _ _ fun j => by simp [e₁])
  have k₁ : f ≫ Limits.Pi.map s = Pi.lift i ≫ Limits.Pi.map h := Limits.Pi.hom_ext _ _ fun j => by simp [e₂]
  have k₂ : g ≫ Limits.Pi.map s = Pi.lift i' ≫ Limits.Pi.map h := Limits.Pi.hom_ext _ _ fun j => by simp [e₃]
  rw [← cancel_mono (L.map (Limits.Pi.map s)), ← L.map_comp, ← L.map_comp, k₁, k₂, L.map_comp, L.map_comp, k]

theorem hom_ext (hY : ∀ j, P (Y j)) (φ ψ : L.obj X ⟶ L.obj (∏ᶜ Y)) (e : ∀ j, φ ≫ L.map (Pi.π Y j) = ψ ≫ L.map (Pi.π Y j)) : φ = ψ := by
  obtain ⟨Z, f, g, s, _, hf, hg⟩ : ∃ (Z : C) (f g : X ⟶ Z) (s : ∏ᶜ Y ⟶ Z),
      IsIso (L.map s) ∧ φ ≫ L.map s = L.map f ∧ ψ ≫ L.map s = L.map g := by
    obtain ⟨_, f, s, -, _, hf⟩ := b.roof φ
    obtain ⟨Z, g, t, -, _, hg⟩ := b.roof (ψ ≫ L.map s)
    exact ⟨Z, f ≫ t, g, s ≫ t, by rw [L.map_comp]; infer_instance, by simp [← hf, ← hg]⟩
  choose V a t hV ht k using fun j => b.roof (inv (L.map s) ≫ L.map (Pi.π Y j))
  have := w t hY hV ht
  rw [b.map_ext w hV (Limits.Pi.map t) (s ≫ Pi.lift a) fun j => by simp [← k], L.map_comp, isIso_comp_left_iff] at this
  rw [← cancel_mono (L.map s), hf, hg, ← cancel_mono (L.map (Pi.lift a)), ← L.map_comp, ← L.map_comp]
  exact b.map_ext w hV _ _ fun j => by simp [← k, ← hf, ← hg, reassoc_of% e j]

variable [L.EssSurj]

theorem existsUnique (hY : ∀ j, P (Y j)) {A : E} (φ : ∀ j, A ⟶ L.obj (Y j)) :
    ∃! ψ : A ⟶ L.obj (∏ᶜ Y), ∀ j, ψ ≫ L.map (Pi.π Y j) = φ j := by
  have e := L.objObjPreimageIso A
  refine existsUnique_of_exists_of_unique ?_ fun u v hu hv => (cancel_epi e.hom).1 (b.hom_ext w hY _ _ fun j => by simp [hu, hv])
  choose Z f s hZ hs k using fun j => b.roof (e.hom ≫ φ j)
  have := w s hY hZ hs
  refine ⟨e.inv ≫ L.map (Pi.lift f) ≫ inv (L.map (Limits.Pi.map s)), fun j => (cancel_mono (L.map (s j))).1 ?_⟩
  simp only [Category.assoc]
  rw [← L.map_comp, ← Limits.Pi.map_π s, L.map_comp, IsIso.inv_hom_id_assoc, ← L.map_comp, CompatibilityTheory.CategoryTheory.Limits.Pi.lift_π, ← k]
  simp

def isLimit (hY : ∀ j, P (Y j)) : IsLimit (L.mapCone (limit.cone (Discrete.functor Y))) := .ofExistsUnique fun s =>
  let ⟨ψ, h, u⟩ := b.existsUnique w hY (A := s.pt) fun j => s.π.app ⟨j⟩
  ⟨ψ, fun j => h j.as, fun v hv => u v fun j => hv ⟨j⟩⟩

theorem hasProducts : HasProductsOfShape J E := ⟨fun K => by
  obtain ⟨Y, hY, ⟨e⟩⟩ := b.exists_iso K
  exact (hasLimit_iff_of_iso e).1 ⟨_, b.isLimit w hY⟩⟩

theorem preservesProducts (G : E ⥤ E') (h : ∀ Y : J → C, (∀ j, P (Y j)) → PreservesLimit (Discrete.functor Y) (L ⋙ G)) :
    PreservesLimitsOfShape (Discrete J) G := ⟨fun {K} => by
  obtain ⟨Y, hY, ⟨e⟩⟩ := b.exists_iso K
  have := preservesLimit_of_preserves_limit_cone (F := G) (b.isLimit w hY) ((h Y hY).1 (limit.isLimit _)).some
  exact preservesLimit_of_iso_diagram G e⟩

end Brown
end ArtinAllFields.GammaSpaceModel.Prods
