import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.GaloisDescent
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

variable {S S' S'' : Scheme.{0}} {b : S' ⟶ S} {T C Z : Over S} {T' C' Z' : Over S'}
  {T'' C'' Z'' : Over S''} {t : T'.left ⟶ T.left} {p : C'.left ⟶ C.left} {q : Z'.left ⟶ Z.left}

theorem isPullback_square (C : Over S) : IsPullback (fst C C).left (snd C C).left C.hom C.hom :=
  .of_hasPullback _ _

theorem exists_baseChange (b : S' ⟶ S) (T : Over S) :
    ∃ (T' : Over S') (t : T'.left ⟶ T.left), IsPullback t T'.hom T.hom b :=
  ⟨.mk (pullback.snd T.hom b), pullback.fst _ _, .of_hasPullback _ _⟩

def Commutes (t : T'.left ⟶ T.left) (p : C'.left ⟶ C.left) (x' : T' ⟶ C') (x : T ⟶ C) : Prop :=
  x'.left ≫ p = t ≫ x.left

namespace Commutes
variable {x y : T ⟶ C} {x' y' : T' ⟶ C'}

theorem eq (h : Commutes t p x' x) : x'.left ≫ p = t ≫ x.left := h

theorem id : Commutes p p (𝟙 _) (𝟙 _) := (Category.id_comp p).trans (Category.comp_id p).symm

theorem comp {g : C ⟶ Z} {g' : C' ⟶ Z'} (h : Commutes t p x' x) (hg : Commutes p q g' g) :
    Commutes t q (x' ≫ g') (x ≫ g) := by
  rw [Commutes, Over.comp_left, Over.comp_left, Category.assoc, hg.eq, reassoc_of% h.eq]

theorem trans {t' p'} {x'' : T'' ⟶ C''} (h' : Commutes t' p' x'' x') (h : Commutes t p x' x) :
    Commutes (t' ≫ t) (p' ≫ p) x'' x := by
  rw [Commutes, reassoc_of% h'.eq, h.eq, Category.assoc]

theorem comp_hom (h : Commutes t p x' x) (hp : p ≫ C.hom = C'.hom ≫ b) :
    t ≫ T.hom = T'.hom ≫ b := by
  rw [← Over.w x, ← reassoc_of% h.eq, hp, Over.w_assoc]

theorem unique_left (hp : IsPullback p C'.hom C.hom b) (hx : Commutes t p x' x)
    (hy : Commutes t p y' x) : x' = y' :=
  Over.OverMorphism.ext (hp.hom_ext (hx.eq.trans hy.eq.symm) ((Over.w x').trans (Over.w y').symm))

theorem unique_right [Epi t] (hx : Commutes t p x' x) (hy : Commutes t p x' y) : x = y :=
  Over.OverMorphism.ext ((cancel_epi t).1 (hx.eq.symm.trans hy.eq))

theorem exists_left (hp : IsPullback p C'.hom C.hom b) (ht : t ≫ T.hom = T'.hom ≫ b) (x : T ⟶ C) :
    ∃ x', Commutes t p x' x :=
  have h : (t ≫ x.left) ≫ C.hom = T'.hom ≫ b := by rw [Category.assoc, Over.w, ht]
  ⟨Over.homMk (hp.lift _ _ h) (hp.lift_snd _ _ h), hp.lift_fst _ _ h⟩

end Commutes

structure IsProductMap (p : C'.left ⟶ C.left) (r : (C' ⊗ C').left ⟶ (C ⊗ C).left) : Prop where
  first : Commutes r p (fst _ _) (fst _ _)
  second : Commutes r p (snd _ _) (snd _ _)

theorem exists_isProductMap (hp : p ≫ C.hom = C'.hom ≫ b) : ∃ r, IsProductMap p r :=
  have h : ((fst C' C').left ≫ p) ≫ C.hom = ((snd C' C').left ≫ p) ≫ C.hom := by
    rw [Category.assoc, Category.assoc, hp, Over.w_assoc, Over.w_assoc]
  ⟨_, ((isPullback_square C).lift_fst _ _ h).symm, ((isPullback_square C).lift_snd _ _ h).symm⟩

namespace IsProductMap
variable {r : (C' ⊗ C').left ⟶ (C ⊗ C).left} (h : IsProductMap p r)
include h

theorem unique {r'} (h' : IsProductMap p r') : r = r' :=
  (isPullback_square C).hom_ext (h.first.eq.symm.trans h'.first) (h.second.eq.symm.trans h'.second)

theorem comp {p' : C''.left ⟶ C'.left} {r'} (h' : IsProductMap p' r') :
    IsProductMap (p' ≫ p) (r' ≫ r) :=
  ⟨h'.first.trans h.first, h'.second.trans h.second⟩

theorem commutes_lift {x y : T ⟶ C} {x' y' : T' ⟶ C'} (hx : Commutes t p x' x)
    (hy : Commutes t p y' y) : Commutes t r (lift x' y') (lift x y) := by
  refine (isPullback_square C).hom_ext ?_ ?_
  · rw [Category.assoc, ← h.first.eq, ← Over.comp_left_assoc, lift_fst, Category.assoc,
      ← Over.comp_left, lift_fst, hx.eq]
  · rw [Category.assoc, ← h.second.eq, ← Over.comp_left_assoc, lift_snd, Category.assoc,
      ← Over.comp_left, lift_snd, hy.eq]

theorem isPullback (hp : IsPullback p C'.hom C.hom b) :
    IsPullback r (C' ⊗ C').hom (C ⊗ C).hom b := by
  have H := (isPullback_square C').paste_horiz hp
  rw [h.first.eq, ← hp.w] at H
  have H' := (H.of_right h.second.eq.symm (isPullback_square C)).paste_vert hp
  rwa [Over.w, Over.w] at H'

end IsProductMap

def Intertwines (p : C'.left ⟶ C.left) (q : Z'.left ⟶ Z.left) (f' : C' ⊗ C' ⟶ Z')
    (f : C ⊗ C ⟶ Z) : Prop :=
  ∃ r, IsProductMap p r ∧ Commutes r q f' f

namespace Intertwines
variable {f : C ⊗ C ⟶ Z} {f' : C' ⊗ C' ⟶ Z'}

theorem trans {p' q'} {f'' : C'' ⊗ C'' ⟶ Z''} (h' : Intertwines p' q' f'' f')
    (h : Intertwines p q f' f) : Intertwines (p' ≫ p) (q' ≫ q) f'' f :=
  let ⟨_, hr', hf'⟩ := h'
  let ⟨_, hr, hf⟩ := h
  ⟨_, hr.comp hr', hf'.trans hf⟩

theorem commutes (h : Intertwines p q f' f) {x y : T ⟶ C} {x' y' : T' ⟶ C'} (hx : Commutes t p x' x)
    (hy : Commutes t p y' y) : Commutes t q (lift x' y' ≫ f') (lift x y ≫ f) :=
  let ⟨_, hr, hf⟩ := h
  (hr.commutes_lift hx hy).comp hf

theorem of_eq {D W : Over S} {a : C ⟶ D} {g : Z ⟶ W} {f₀ : D ⊗ D ⟶ W}
    (h : f ≫ g = (a ⊗ₘ a) ≫ f₀) : Intertwines a.left g.left f f₀ :=
  ⟨(a ⊗ₘ a).left, ⟨congrArg CommaMorphism.left (tensorHom_fst a a).symm,
    congrArg CommaMorphism.left (tensorHom_snd a a).symm⟩, congrArg CommaMorphism.left h⟩

theorem of_comp {W : Over S} {g : Z ⟶ W} {f₀ : C ⊗ C ⟶ W} (h : f ≫ g = f₀) :
    Intertwines (𝟙 _) g.left f f₀ :=
  of_eq (a := 𝟙 C) (by simpa using h)

theorem refl : Intertwines (𝟙 _) (𝟙 _) f f := of_comp (Category.comp_id f)

theorem cancel_right (h : Intertwines p q f' f) (hq : IsPullback q Z'.hom Z.hom b) {D W : Over S'}
    {a : D ⟶ C'} {g : W ⟶ Z'} {f₀ : D ⊗ D ⟶ W} (h₀ : Intertwines (a.left ≫ p) (g.left ≫ q) f₀ f) :
    f₀ ≫ g = (a ⊗ₘ a) ≫ f' := by
  obtain ⟨r, hr, hf⟩ := h₀
  have H := h.commutes (x' := fst _ _ ≫ a) (y' := snd _ _ ≫ a)
    ((Category.assoc ..).trans hr.first) ((Category.assoc ..).trans hr.second)
  rw [lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] at H
  exact Commutes.unique_left hq ((Category.assoc ..).trans hf) H

theorem cancel_left (h : Intertwines p q f' f) (hp : ∀ r, IsProductMap p r → Epi r) {D W : Over S}
    {a : C ⟶ D} {g : Z ⟶ W} {f₀ : D ⊗ D ⟶ W} (h₀ : Intertwines (p ≫ a.left) (q ≫ g.left) f' f₀) :
    f ≫ g = (a ⊗ₘ a) ≫ f₀ := by
  obtain ⟨r, hr, hf⟩ := h
  have := hp r hr
  have H := h₀.commutes (x := fst _ _ ≫ a) (y := snd _ _ ≫ a)
    ((reassoc_of% hr.first.eq) a.left) ((reassoc_of% hr.second.eq) a.left)
  rw [lift_fst_snd, Category.id_comp, lift_fst_comp_snd_comp] at H
  exact Commutes.unique_right ((reassoc_of% hf.eq) g.left) H

end Intertwines

section groups
variable [GrpObj Z] [GrpObj Z']

theorem Intertwines.exists_monoidHom (h : Intertwines q q μ[Z'] μ[Z]) (hq : q ≫ Z.hom = Z'.hom ≫ b)
    (ht : t ≫ T.hom = T'.hom ≫ b) : ∃ (U : Over S) (v : U ⟶ T) (ψ : (T' ⟶ Z') →* (U ⟶ Z)),
      ∀ x' x, ψ x' = v ≫ x ↔ Commutes t q x' x := by
  let U := Over.mk (T'.hom ≫ b)
  have w (x : T' ⟶ Z') : (x.left ≫ q) ≫ Z.hom = T'.hom ≫ b := by
    rw [Category.assoc, hq, Over.w_assoc]
  let ψ (x : T' ⟶ Z') : U ⟶ Z := Over.homMk (x.left ≫ q) (w x)
  have hψ (x) : Commutes (T := U) (𝟙 T'.left) q x (ψ x) := (Category.id_comp _).symm
  exact ⟨U, Over.homMk t ht, .mk' ψ fun x y =>
    Over.OverMorphism.ext ((h.commutes (hψ x) (hψ y)).eq.trans (Category.id_comp _)),
    fun _ _ => ⟨congrArg CommaMorphism.left, fun e => Over.OverMorphism.ext e⟩⟩

theorem Intertwines.commutes_one (h : Intertwines q q μ[Z'] μ[Z]) (hq : q ≫ Z.hom = Z'.hom ≫ b)
    (ht : t ≫ T.hom = T'.hom ≫ b) : Commutes t q 1 1 := by
  obtain ⟨U, v, ψ, H⟩ := h.exists_monoidHom hq ht
  rw [← H, map_one, MonObj.comp_one]

theorem Intertwines.commutes_inv (h : Intertwines q q μ[Z'] μ[Z]) (hq : q ≫ Z.hom = Z'.hom ≫ b) :
    Commutes q q (𝟙 Z')⁻¹ (𝟙 Z)⁻¹ := by
  obtain ⟨U, v, ψ, H⟩ := h.exists_monoidHom hq hq
  rw [← H, map_inv, GrpObj.comp_inv, (H _ _).2 .id]

theorem isMonHom_of_mul [GrpObj C] {g : C ⟶ Z} (h : μ[C] ≫ g = (g ⊗ₘ g) ≫ μ[Z]) : IsMonHom g where
  mul_hom := h
  one_hom := by
    have H := (MonoidHom.mk' (fun x : 𝟙_ _ ⟶ C => x ≫ g) fun x y => by
      simp [Hom.mul_def, h]).map_one
    simpa [Hom.one_def] using H

variable (Z b) in
theorem exists_baseChange_group : ∃ (Z' : Over S') (_ : GrpObj Z') (q : Z'.left ⟶ Z.left),
    IsPullback q Z'.hom Z.hom b ∧ Intertwines q q μ[Z'] μ[Z] := by
  let F := Over.pullback b
  let π (X : Over S) : (F.obj X).left ⟶ X.left := pullback.fst _ _
  have H (g : Z ⊗ Z ⟶ Z) : Commutes ((Functor.LaxMonoidal.μ F Z Z).left ≫ π _) (π Z)
      (Functor.LaxMonoidal.μ F Z Z ≫ F.map g) g :=
    Commutes.comp (x := 𝟙 _) (p := π _) (Category.comp_id _).symm (pullback.lift_fst ..)
  refine ⟨F.obj Z, Functor.grpObjObj, π Z, .of_hasPullback _ _, _, ⟨?_, ?_⟩, H μ[Z]⟩
  · simpa only [Functor.Monoidal.μ_fst] using H (fst Z Z)
  · simpa only [Functor.Monoidal.μ_snd] using H (snd Z Z)

end groups
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.GaloisDescent
