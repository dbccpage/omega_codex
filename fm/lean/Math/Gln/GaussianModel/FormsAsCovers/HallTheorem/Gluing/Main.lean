import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.ExactFunctors
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.UniversalProperty

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall

open CategoryTheory Limits RamanujanBound Opposite

universe u v u₁ v₁ u₂ v₂ w

variable {P : Type u} {C : Type u₁} {C' : Type u₂} [Category.{v} P] [Category.{v₁} C] [Abelian C] [Category.{v₂} C'] [Abelian C']

namespace Glue

variable {X Y Z W : C} {f : X ⟶ Z} {g : Y ⟶ Z}

def Within (f : X ⟶ Z) (g : Y ⟶ Z) : Prop := f ≫ cokernel.π g = 0

theorem Within.of_epi (e : W ⟶ X) [Epi e] (k : W ⟶ Y) (h : e ≫ f = k ≫ g) : Within f g := zero_of_epi_comp e (by simp [reassoc_of% h])

theorem Within.of_eq (k : X ⟶ Y) (h : f = k ≫ g) : Within f g := by simp [Within, h]

theorem within_of_exact {S : ShortComplex C} (h : S.Exact) (a : S.X₂ ⟶ Z) : Within (kernel.ι S.g ≫ a) (S.f ≫ a) :=
  have := h.epi_kernelLift; .of_epi (kernel.lift _ _ S.zero) (𝟙 _) (by simp)

variable [SemiLength C]

theorem Within.rank_le (h : Within f g) (q : Z ⟶ W) : rank (f ≫ q) ≤ rank (g ≫ q) := by
  rw [← kernel.lift_ι_assoc _ f h]
  conv_rhs => rw [← Abelian.image.fac g, Category.assoc, rank_epi_comp]
  exact rank_comp_le_right ..

theorem Within.corank_le (h : Within f g) (p : W ⟶ Z) : rank (p ≫ cokernel.π g) ≤ rank (p ≫ cokernel.π f) := by
  rw [← cokernel.π_desc f _ h, ← Category.assoc]; exact rank_comp_le_left ..

variable [Preadditive P] [HasFiniteBiproducts P]

open scoped Freyd in
theorem exists_presentation {T : Formula P} {V : P} (t : T ⟶ (Formula.of P).obj V) : ∃ (N Z : P) (a : N ⟶ V) (b : N ⟶ Z) (B : Formula P) (e : B ⟶ T)
    (i : B ⟶ (Formula.of P).obj N) (w : i ≫ (Formula.of P).map b = 0), Epi e ∧ (ShortComplex.mk _ _ w).Exact ∧ e ≫ t = i ≫ (Formula.of P).map a := by
  obtain ⟨g, hg⟩ := (Freyd.of (Freyd.Ker P)).map_surjective (Freyd.π T ≫ t)
  obtain ⟨a, ha⟩ := Freyd.exists_gen (T := op V) g.unop
  have e := isLimitForkMapOfIsLimit' (Freyd.of (Freyd.Ker P)) _ (CokernelCofork.IsColimit.ofπOp _ _ (Freyd.isColimitπ T.G.unop))
  refine ⟨_, _, a.unop, T.G.unop.rel.unop, _, Freyd.π T, (Freyd.of (Freyd.Ker P)).map T.G.unop.π.op,
    ((ShortComplex.mk _ _ T.G.unop.rel_π).op.map (Freyd.of (Freyd.Ker P))).zero, inferInstanceAs (Epi (Freyd.π (P := Freyd.Ker P) T)),
    ShortComplex.exact_of_f_is_kernel _ e, ?_⟩
  exact hg.symm.trans (.trans (congrArg _ (Quiver.Hom.unop_inj ha.symm)) ((Freyd.of (Freyd.Ker P)).map_comp T.G.unop.π.op ((Freyd.of Pᵒᵖ).map a).op))

end Glue

open Glue

variable [SemiLength C] [SemiLength C']

theorem rank_subformula [Preadditive P] [HasBinaryBiproducts P] (F : P ⥤ C) [F.Additive] {N V Z : P} (a : N ⟶ V) (b : N ⟶ Z) :
    rank (subformula F a b) = rank (F.map (biprod.lift a b)) - rank (F.map b) := by
  have h := rank_comp_eq (F.map (biprod.lift a b)) (F.map biprod.snd)
  rw [show F.map (biprod.lift a b) ≫ F.map biprod.snd = F.map b by simp [← F.map_comp]] at h
  rw [show kernel.ι (F.map b) ≫ F.map (biprod.lift a b) = subformula F a b ≫ F.map biprod.inl by simp [biprod.lift_eq], rank_comp_mono] at h
  linarith

variable (K : Type*) [Ring K] [Linear K C] [Linear K C'] (F : P ⥤ C) (F' : P ⥤ C')

theorem exists_generic [Preadditive P] [HasFiniteBiproducts P] [Linear K P] [F.Additive] [F.Linear K] [F'.Additive] [F'.Linear K] :
    ∃ g : Gluing.{max u v u₁ v₁ u₂ v₂} K F F', g.IsGeneric := by
  obtain ⟨g, h⟩ := exists_gluing_of_exact (Formula.lift F) (Formula.lift F') K
  have η := Formula.liftIso F; have η' := Formula.liftIso F'
  have n {U V} (f : U ⟶ V) : F.map f ≫ η.inv.app V = η.inv.app U ≫ (Formula.lift F).map ((Formula.of P).map f) := η.inv.naturality f
  have m {U V} (f : U ⟶ V) : (Formula.lift F).map ((Formula.of P).map f) ≫ η.hom.app V = η.hom.app U ≫ F.map f := η.hom.naturality f
  have n' {U V} (f : U ⟶ V) : (Formula.lift F').map ((Formula.of P).map f) ≫ η'.hom.app V = η'.hom.app U ≫ F'.map f := η'.hom.naturality f
  refine ⟨⟨g.toCommon, fun V => g.J.map (η.inv.app V) ≫ g.app _ ≫ g.J'.map (η'.hom.app V), fun f => ?_⟩, fun {V X Y} p q c le => ?_⟩
  · rw [← Functor.map_comp_assoc, n, Functor.map_comp_assoc, reassoc_of% g.naturality, ← Functor.map_comp, n']; simp
  refine (h (p ≫ η.inv.app V) (η'.hom.app V ≫ q) fun t _ => ?_).trans (le_of_eq (congrArg rank (by simp)))
  obtain ⟨N, Z, a, b, B, e, i, w, _, ex, fac⟩ := exists_presentation t
  refine (le a b).trans (add_le_add ?_ ?_)
  · have : Within ((Formula.lift F).map t ≫ η.hom.app V) (subformula F a b) := .of_epi ((Formula.lift F).map e)
      (kernel.lift _ ((Formula.lift F).map i ≫ η.hom.app N) (by rw [Category.assoc, ← m, ← Functor.map_comp_assoc, w]; simp))
      (by rw [kernel.lift_ι_assoc, ← Functor.map_comp_assoc, fac, Functor.map_comp_assoc, m, Category.assoc])
    refine le_of_eq_of_le (congrArg rank ?_) (rank_comp_le_left _ (cokernel.desc _ _ ((Category.assoc ..).symm.trans this)))
    simp
  · have x : (ShortComplex.mk ((Formula.lift F').map i ≫ η'.hom.app N) (F'.map b) (by rw [Category.assoc, ← n', ← Functor.map_comp_assoc, w]; simp)).Exact :=
      ShortComplex.exact_of_iso (by exact ShortComplex.isoMk (.refl _) (η'.app N) (η'.app Z) (by simp) (n' b).symm) (ex.map (Formula.lift F'))
    refine ((within_of_exact x (F'.map a)).rank_le q).trans (le_of_eq_of_le (congrArg rank ?_) (rank_comp_le_right ((Formula.lift F').map e) _))
    dsimp only; rw [← Functor.map_comp_assoc _ e, fac, Functor.map_comp_assoc, reassoc_of% n' a]; simp

namespace Gluing.IsGeneric

variable {K F F'} {g : Gluing.{w} K F F'} (h : g.IsGeneric) {V : P} {c : ℝ}

include h

theorem le_rank (l : ∀ {N Z : P} (a : N ⟶ V) (b : N ⟶ Z), c + rank (subformula F a b) ≤ len (F.obj V) + rank (subformula F' a b)) :
    c ≤ rank (g.app V) := by
  refine (h (𝟙 _) (𝟙 (F'.obj V)) fun a b => ?_).trans (by simp)
  rw [Category.id_comp, Category.comp_id, rank_of_epi, len_cokernel]; linarith [l a b]

theorem mono (l : ∀ {N Z : P} (a : N ⟶ V) (b : N ⟶ Z), rank (subformula F a b) ≤ rank (subformula F' a b)) : Mono (g.app V) :=
  (mono_iff_rank _).2 ((rank_le_src _).antisymm (h.le_rank fun a b => by rw [len_obj g.J.toFunctor]; linarith [l a b]))

theorem epi (l : ∀ {N Z : P} (a : N ⟶ V) (b : N ⟶ Z), len (cokernel (subformula F' a b)) ≤ len (cokernel (subformula F a b))) : Epi (g.app V) :=
  (epi_iff_rank _).2 ((rank_le_tgt _).antisymm (h.le_rank fun a b => by
    have := l a b; rw [len_cokernel, len_cokernel] at this; rw [len_obj g.J'.toFunctor]; linarith))

variable [Preadditive P] [F.Additive] [F'.Additive]

theorem isIso [HasBinaryBiproducts P] (e : ∀ {U V : P} (f : U ⟶ V), rank (F.map f) = rank (F'.map f)) (V : P) : IsIso (g.app V) :=
  have := h.mono (V := V) fun a b => by rw [rank_subformula, rank_subformula, e, e]
  isIso_of_mono_of_len_le _ (by simpa [len_obj g.J.toFunctor, len_obj g.J'.toFunctor] using (e (𝟙 V)).ge)

theorem of_weakKernels (k : ∀ {N Z : P} (b : N ⟶ Z), ∃ (M : P) (i : M ⟶ N) (w : i ≫ b = 0), ((ShortComplex.mk i b w).map F).Exact)
    {X : C} {Y : C'} (p : X ⟶ F.obj V) (q : F'.obj V ⟶ Y) (l : ∀ {T : P} (t : T ⟶ V), c ≤ rank (p ≫ cokernel.π (F.map t)) + rank (F'.map t ≫ q)) :
    c ≤ rank (g.J.map p ≫ g.app V ≫ g.J'.map q) := h p q fun a b => by
  obtain ⟨M, i, w, e⟩ := k b
  refine (l (i ≫ a)).trans (add_le_add (Within.corank_le ?_ p) (Within.rank_le (.of_eq (kernel.lift _ (F'.map i) (by simp [← F'.map_comp, w])) (by simp)) q))
  rw [F.map_comp]; exact within_of_exact e (F.map a)

end Gluing.IsGeneric

end FormsAsCovers.Hall
