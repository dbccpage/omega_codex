import Mathlib
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Pretriangulated
namespace ArtinAllFields.GammaSpaceModel.StableCategory
variable {T D : Type*} [Category* T] [Preadditive T] [HasShift T ℤ]

def triIso {X Y Z X' Y' Z' : T} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ X'⟦(1 : ℤ)⟧}
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') (h1 : f ≫ b.hom = a.hom ≫ f') (h2 : g ≫ c.hom = b.hom ≫ g')
    (h3 : h ≫ a.hom⟦(1 : ℤ)⟧' = c.hom ≫ h') : Triangle.mk f g h ≅ Triangle.mk f' g' h' := Triangle.isoMk _ _ a b c h1 h2 h3

def Fills (A B : Triangle T) : Prop := ∀ a b, A.mor₁ ≫ b = a ≫ B.mor₁ → ∃ φ : A ⟶ B, φ.hom₁ = a ∧ φ.hom₂ = b

omit [Preadditive T] in
lemma Fills.of_iso {A B A' B' : Triangle T} (h : Fills A B) (e : A ≅ A') (e' : B ≅ B') : Fills A' B' := fun a b w => by
  obtain ⟨φ, h1, h2⟩ := h (e.hom.hom₁ ≫ a ≫ e'.inv.hom₁) (e.hom.hom₂ ≫ b ≫ e'.inv.hom₂) (by simp [reassoc_of% w])
  exact ⟨e.inv ≫ φ ≫ e'.hom, by simp [h1], by simp [h2]⟩

lemma Fills.of_rotate {A B : Triangle T} (h : Fills A.rotate.rotate.rotate B.rotate.rotate.rotate) : Fills A B := fun a b w => by
  let s := shiftFunctor T (1 : ℤ)
  obtain ⟨⟨a', b', c, _, h2, h3⟩, rfl, rfl⟩ := h (s.map a) (s.map b) (by
    show (-s.map A.mor₁) ≫ s.map b = s.map a ≫ (-s.map B.mor₁)
    simp [← Functor.map_comp, w])
  obtain ⟨c, rfl⟩ := s.map_surjective (X := A.obj₃) (Y := B.obj₃) c
  have h2 : (-s.map A.mor₂) ≫ s.map c = s.map b ≫ (-s.map B.mor₂) := h2
  have h3 : (-s.map A.mor₃) ≫ s.map (s.map a) = s.map c ≫ (-s.map B.mor₃) := h3
  exact ⟨⟨a, b, c, w, s.map_injective (by simpa using h2), s.map_injective (by simpa using h3)⟩, rfl, rfl⟩

variable (P : Triangle T → Prop)

def AllMapsHaveCones (X Y : T) : Prop := ∀ f : X ⟶ Y, ∃ (Z : T) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), P (Triangle.mk f g h)

structure Seed : Prop where
  iso {A B} : (A ≅ B) → P A → P B
  rot {A} : P A → P A.rotate
  fills {A B} : P A → P B → Fills A B
  ex (X Y : T) : ∃ n : ℕ, AllMapsHaveCones P (X⟦(n : ℤ)⟧) (Y⟦(n : ℤ)⟧)

def Dist (A : Triangle T) : Prop := ∃ n, P (Triangle.rotate^[n] A)

variable {P}

omit [Preadditive T] in
lemma AllMapsHaveCones.of_iso (iso : ∀ {A B}, (A ≅ B) → P A → P B) {X Y X' Y' : T} (h : AllMapsHaveCones P X Y) (e : X ≅ X') (e' : Y ≅ Y') : AllMapsHaveCones P X' Y' := fun f => by
  obtain ⟨Z, g, k, h⟩ := h (e.hom ≫ f ≫ e'.inv)
  exact ⟨Z, e'.inv ≫ g, k ≫ e.hom⟦(1 : ℤ)⟧', iso (triIso e e' (Iso.refl _) (by simp) (by simp) (by simp)) h⟩

namespace Seed
variable (s : Seed P)
include s

lemma dist_iso {A B : Triangle T} (e : A ≅ B) : Dist P A → Dist P B := by
  refine Exists.imp fun n => ?_
  induction n generalizing A B with
  | zero => exact s.iso e
  | succ n ih => exact ih ((rotate T).mapIso e)

lemma mono {A : Triangle T} {n m : ℕ} (h : P (Triangle.rotate^[n] A)) (le : n ≤ m) : P (Triangle.rotate^[m] A) := by
  induction le with
  | refl => exact h
  | step _ ih => rw [Function.iterate_succ_apply']; exact s.rot ih

lemma dist_rotate (A : Triangle T) : Dist P A ↔ Dist P A.rotate :=
  ⟨fun ⟨n, h⟩ => ⟨n, (s.mono h n.le_succ :)⟩, fun ⟨n, h⟩ => ⟨n + 1, h⟩⟩

lemma dist_fills {A B : Triangle T} : Dist P A → Dist P B → Fills A B := by
  have key (n : ℕ) : ∀ A B : Triangle T, Fills (Triangle.rotate^[3 * n] A) (Triangle.rotate^[3 * n] B) → Fills A B := by
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih => exact fun A B h => (ih _ _ h).of_rotate
  rintro ⟨n, h⟩ ⟨m, h'⟩
  exact key (n + m) _ _ (s.fills (s.mono h (by omega)) (s.mono h' (by omega)))

lemma ex_of_shift {X Y : T} (h : AllMapsHaveCones (Dist P) (X⟦(1 : ℤ)⟧) (Y⟦(1 : ℤ)⟧)) : AllMapsHaveCones (Dist P) X Y := fun f => by
  obtain ⟨Z, g, k, h⟩ := h (-f⟦(1 : ℤ)⟧')
  have e := (shiftFunctor T (1 : ℤ)).objObjPreimageIso Z
  refine ⟨_, (shiftFunctor T (1 : ℤ)).preimage (-(g ≫ e.inv)), (shiftFunctor T (1 : ℤ)).preimage (-(e.hom ≫ k)), ?_⟩
  rw [s.dist_rotate, s.dist_rotate, s.dist_rotate]
  exact s.dist_iso (triIso (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp)) h

lemma dist_ex (X Y : T) : AllMapsHaveCones (Dist P) X Y := by
  obtain ⟨n, h⟩ := s.ex X Y
  replace h : AllMapsHaveCones (Dist P) (X⟦(n : ℤ)⟧) (Y⟦(n : ℤ)⟧) := fun f => let ⟨Z, g, k, h⟩ := h f; ⟨Z, g, k, 0, h⟩
  induction n with
  | zero => exact h.of_iso s.dist_iso ((shiftFunctorZero T ℤ).app X) ((shiftFunctorZero T ℤ).app Y)
  | succ n ih => exact ih (s.ex_of_shift (h.of_iso s.dist_iso ((shiftFunctorAdd T (n : ℤ) 1).app X) ((shiftFunctorAdd T (n : ℤ) 1).app Y)))

theorem exists_pretriangulated [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Category* D] [Preadditive D] [HasShift D ℤ]
    [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (G : T ⥤ D) [G.CommShift ℤ] [G.Additive]
    [G.ReflectsIsomorphisms] (hG : ∀ A, P A → G.mapTriangle.obj A ∈ distTriang D) :
    ∃ _ : Pretriangulated T, G.IsTriangulated ∧ ∀ A, P A → A ∈ distTriang T := by
  have ex (A) : Dist P A → G.mapTriangle.obj A ∈ distTriang D := by
    rintro ⟨n, h⟩
    induction n generalizing A with
    | zero => exact hG A h
    | succ n ih =>
      rw [rotate_distinguished_triangle]
      exact isomorphic_distinguished _ (ih _ h) _ (G.mapTriangleRotateIso.app A)
  let _ : Pretriangulated T :=
    { distinguishedTriangles := {A | Dist P A}
      isomorphic_distinguished _ h _ e := s.dist_iso e.symm h
      contractible_distinguished X := by
        obtain ⟨Z, g, k, h⟩ := s.dist_ex X X (𝟙 X)
        have z : IsZero (G.obj Z) := Triangle.isZero₃_of_isIso₁ _ (ex _ h) (G.map_isIso (𝟙 X))
        have := z.isIso z (G.map 0)
        have := isIso_of_reflects_iso (0 : Z ⟶ Z) G
        have z := IsZero.of_mono_zero Z Z
        exact s.dist_iso (triIso (Iso.refl _) (Iso.refl _) z.isoZero rfl
          ((isZero_zero T).eq_of_tgt _ _) (z.eq_of_src _ _)) h
      distinguished_cocone_triangle f := s.dist_ex _ _ f
      rotate_distinguished_triangle := s.dist_rotate
      complete_distinguished_triangle_morphism A B h h' a b w := by
        obtain ⟨φ, rfl, rfl⟩ := s.dist_fills h h' a b w
        exact ⟨φ.hom₃, φ.comm₂, φ.comm₃⟩ }
  exact ⟨inferInstance, ⟨ex⟩, fun A h => ⟨0, h⟩⟩

end Seed
end ArtinAllFields.GammaSpaceModel.StableCategory
