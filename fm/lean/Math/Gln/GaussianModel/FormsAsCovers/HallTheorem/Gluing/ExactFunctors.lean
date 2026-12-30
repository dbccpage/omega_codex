import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.Defs
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.CommaCategory
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.Sections
import Gln.GaussianModel.Ramanujan.Field.Spaces.SplitCategories

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Hall.Glue

open CategoryTheory Limits RamanujanBound ZeroObject

noncomputable section

universe u v u₁ v₁ u₂ v₂

variable {A : Type u} {C : Type u₁} {C' : Type u₂} [Category.{v} A] [Abelian A] [Category.{v₁} C] [Abelian C] [Category.{v₂} C'] [Abelian C']
  [SemiLength C] [SemiLength C'] (Φ : A ⥤ C) (Φ' : A ⥤ C') [Φ.Additive] [PreservesFiniteLimits Φ] [Φ'.Additive] [PreservesFiniteLimits Φ']
  [PreservesFiniteColimits Φ']

local instance instPreservesFiniteLimitsCommaIdCompSnd : PreservesFiniteLimits (Comma.snd (𝟭 C) Φ ⋙ Φ') := comp_preservesFiniteLimits ..

abbrev Tri := Comma (𝟭 C') (Comma.snd (𝟭 C) Φ ⋙ Φ')

@[reducible] def inl : C ⥤ Tri Φ Φ' where
  obj P := ⟨0, ⟨P, 0, 0⟩, 0⟩
  map f := ⟨0, ⟨f, 0, by simp⟩, by simp⟩

@[reducible] def inr : C' ⥤ Tri Φ Φ' where
  obj P := ⟨P, ⟨0, 0, 0⟩, 0⟩
  map f := ⟨f, ⟨0, 0, by simp⟩, by simp⟩

instance : (inl Φ Φ').Additive where
instance : (inr Φ Φ').Additive where

variable {Φ} in
abbrev over {X : C} {V : A} (p : X ⟶ Φ.obj V) : Tri Φ Φ' := ⟨Φ'.obj V, ⟨X, V, p⟩, 𝟙 _⟩

def nu (X : Tri Φ Φ') : ℝ := len X.right.left + len X.left - len (Φ'.obj X.right.right)

variable {Φ Φ'} {X Y Z : Tri Φ Φ'} {c : ℝ}

instance (i : Y ⟶ X) [Mono i] : Mono i.left := (Comma.fst _ _).map_mono i
instance (i : Y ⟶ X) [Mono i] : Mono i.right.left := (Comma.snd _ _ ⋙ Comma.fst _ _).map_mono i
instance (i : Y ⟶ X) [Mono i] : Mono i.right.right := (Comma.snd _ _ ⋙ Comma.snd _ _).map_mono i

theorem nu_le (i : Y ⟶ X) [Mono i] : nu Φ Φ' Y ≤ len X.right.left + len X.left := by
  unfold nu; linarith [len_le_of_mono i.left, len_le_of_mono i.right.left, len_nonneg (Φ'.obj Y.right.right)]

variable (Φ Φ') in
theorem euler : IsEuler (nu Φ Φ') := by
  refine ⟨fun S h => ?_, fun X => ⟨_, fun _ i _ => nu_le i⟩⟩
  have k := h.map_of_exact (Comma.snd _ _)
  have a := len_add _ (h.map_of_exact (Comma.fst _ _))
  have b := len_add _ (k.map_of_exact (Comma.fst _ _))
  have c := len_add _ ((k.map_of_exact (Comma.snd _ _)).map_of_exact Φ')
  exact (congr($b + $a - $c)).trans (by
    change len S.X₁.right.left + len S.X₃.right.left + (len S.X₁.left + len S.X₃.left) - (len (Φ'.obj S.X₁.right.right) + len (Φ'.obj S.X₃.right.right)) = _
    unfold nu; ring)

local notation "H" => IsEuler.sections (euler Φ Φ')

theorem len_le (X : Tri Φ Φ') : len ((H).obj X) ≤ len X.right.left + len X.left := by
  rw [IsEuler.len_sections]; exact nuPlus_le fun _ i _ => nu_le i

theorem le_rank (f : X ⟶ Z) (h : ∀ Y (i : Y ⟶ X), Mono i → i ≫ f = 0 → nu Φ Φ' Y ≤ c) : len ((H).obj X) ≤ rank ((H).map f) + c := by
  rw [IsEuler.len_sections, IsEuler.rank_sections]
  linarith [nuPlus_le (X := kernel f) fun Y i _ => h Y (i ≫ kernel.ι f) inferInstance (by simp)]

theorem le_len (X : Tri Φ Φ') : nu Φ Φ' X ≤ len ((H).obj X) := by
  rw [IsEuler.len_sections]; exact (euler Φ Φ').le_plus (𝟙 X)

theorem len_add_rank_le {B : Type*} [Category B] [Abelian B] [SemiLength B] {X Y Z : B} (i : X ⟶ Y) [Mono i] (f : Y ⟶ Z) (w : i ≫ f = 0) :
    len X + rank f ≤ len Y := rank_of_mono i ▸ rank_add_rank_le w

theorem rank_map_le {B D : Type*} [Category B] [Abelian B] [SemiLength B] [Category D] [Abelian D] [SemiLength D] (G : B ⥤ D)
    (h : ∀ X, len (G.obj X) ≤ len X) {X Y : B} (f : X ⟶ Y) : rank (G.map f) ≤ rank f := by
  conv_lhs => rw [← image.fac f, G.map_comp]
  exact (rank_comp_le_mid _ _).trans (h _)

theorem len_obj_zero : len (Φ'.obj 0) = 0 := len_of_isZero (Φ'.map_isZero (isZero_zero _))

theorem rank_inl {P Q : C} (f : P ⟶ Q) : rank ((inl Φ Φ' ⋙ H).map f) = 1 * rank f := by
  rw [one_mul]
  refine (rank_map_le (inl Φ Φ' ⋙ H) (fun P => (len_le _).trans (by simp)) f).antisymm ?_
  have := (le_len _).trans <| le_rank (c := len P - rank f) ((inl Φ Φ').map f) fun Y i _ w => by
    have a : len Y.left ≤ len (0 : C') := len_le_of_mono i.left
    have b : _ ≤ len P := len_add_rank_le i.right.left f (congrArg (·.right.left) w)
    unfold nu; linarith [len_zero (C := C'), len_nonneg (Φ'.obj Y.right.right)]
  simp only [nu, len_zero, len_obj_zero] at this
  change _ ≤ rank ((H).map ((inl Φ Φ').map f)); linarith

theorem rank_inr {P Q : C'} (f : P ⟶ Q) : rank ((inr Φ Φ' ⋙ H).map f) = 1 * rank f := by
  rw [one_mul]
  refine (rank_map_le (inr Φ Φ' ⋙ H) (fun P => (len_le _).trans (by simp)) f).antisymm ?_
  have := (le_len _).trans <| le_rank (c := len P - rank f) ((inr Φ Φ').map f) fun Y i _ w => by
    have a : len Y.right.left ≤ len (0 : C) := len_le_of_mono i.right.left
    have b : _ ≤ len P := len_add_rank_le i.left f (congrArg (·.left) w)
    unfold nu; linarith [len_zero (C := C), len_nonneg (Φ'.obj Y.right.right)]
  simp only [nu, len_zero, len_obj_zero] at this
  change _ ≤ rank ((H).map ((inr Φ Φ').map f)); linarith

variable {P : C} {Q : C'} {V : A}

variable (Φ') in
abbrev toLeft (p : P ⟶ Φ.obj V) : over Φ' p ⟶ (inl Φ Φ').obj P := ⟨0, ⟨𝟙 _, 0, by simp⟩, by simp⟩

abbrev toRight (p : P ⟶ Φ.obj V) (q : Φ'.obj V ⟶ Q) : over Φ' p ⟶ (inr Φ Φ').obj Q := ⟨q, ⟨0, 0, by simp⟩, by simp⟩

theorem len_left_le {p : P ⟶ Φ.obj V} (q : Φ'.obj V ⟶ Q) (i : Y ⟶ over Φ' p) [Mono i] (z : i.left ≫ q = 0) :
    len Y.left + rank (Φ'.map i.right.right ≫ q) ≤ len (Φ'.obj Y.right.right) := by
  have w : Y.hom ≫ Φ'.map i.right.right = i.left := i.w.symm.trans (Category.comp_id _)
  have : Mono Y.hom := mono_of_mono_fac w
  exact len_add_rank_le Y.hom _ (((reassoc_of% w) q).trans z)

instance : IsIso ((H).map (toLeft Φ' (𝟙 (Φ.obj V)))) := by
  have a := le_rank (c := 0) (toLeft Φ' (𝟙 (Φ.obj V))) fun Y i _ w => by
    have a := len_left_le (0 : _ ⟶ (0 : C')) i (by simp)
    have b : _ ≤ len (Φ.obj V) := len_add_rank_le i.right.left (𝟙 (Φ.obj V)) (congrArg (·.right.left) w)
    simp only [comp_zero, rank_zero, rank_id] at a b
    unfold nu; linarith
  have : Mono ((H).map (toLeft Φ' (𝟙 (Φ.obj V)))) := (mono_iff_rank _).2 ((rank_le_src _).antisymm (by linarith))
  exact isIso_of_mono_of_len_le _ ((len_le _).trans (le_trans (by simp [nu]) (le_len _)))

variable (Φ Φ') in
def app (V : A) : (H).obj ((inl Φ Φ').obj (Φ.obj V)) ⟶ (H).obj ((inr Φ Φ').obj (Φ'.obj V)) :=
  inv ((H).map (toLeft Φ' (𝟙 (Φ.obj V)))) ≫ (H).map (toRight (𝟙 _) (𝟙 _))

theorem toLeft_app (p : P ⟶ Φ.obj V) (q : Φ'.obj V ⟶ Q) :
    (H).map (toLeft Φ' p) ≫ (H).map ((inl Φ Φ').map p) ≫ app Φ Φ' V ≫ (H).map ((inr Φ Φ').map q) = (H).map (toRight p q) := by
  have : toLeft Φ' p ≫ (inl Φ Φ').map p = (⟨𝟙 _, ⟨p, 𝟙 _, by simp⟩, by simp⟩ : over Φ' p ⟶ over Φ' (𝟙 (Φ.obj V))) ≫ toLeft Φ' (𝟙 _) := by ext <;> simp
  rw [← Functor.map_comp_assoc, this, Functor.map_comp_assoc, app, Category.assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 1; ext <;> simp

theorem app_natural {U : A} (f : U ⟶ V) : (H).map ((inl Φ Φ').map (Φ.map f)) ≫ app Φ Φ' V = app Φ Φ' U ≫ (H).map ((inr Φ Φ').map (Φ'.map f)) := by
  have : toLeft Φ' (𝟙 (Φ.obj U)) ≫ (inl Φ Φ').map (Φ.map f) =
      (⟨Φ'.map f, ⟨Φ.map f, f, by simp⟩, by simp⟩ : _ ⟶ over Φ' (𝟙 (Φ.obj V))) ≫ toLeft Φ' (𝟙 _) := by ext <;> simp
  rw [app, app, Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp_assoc, this, Functor.map_comp_assoc, IsIso.hom_inv_id_assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  congr 1; ext <;> simp

variable (K : Type*) [Ring K] [Linear K A] [Linear K C] [Linear K C'] (Φ Φ') [Φ.Linear K] [Φ'.Linear K]

theorem exists_gluing_of_exact : ∃ g : Gluing.{max u v u₁ v₁ u₂ v₂} K Φ Φ', ∀ {V : A} {P : C} {Q : C'} (p : P ⟶ Φ.obj V) (q : Φ'.obj V ⟶ Q) {c : ℝ},
    (∀ {T : A} (t : T ⟶ V), Mono t → c ≤ rank (p ≫ cokernel.π (Φ.map t)) + rank (Φ'.map t ≫ q)) → c ≤ rank (g.J.map p ≫ g.app V ≫ g.J'.map q) := by
  have : (inl Φ Φ').Linear K := ⟨fun f k => Comma.hom_ext _ _ (smul_zero k).symm (Comma.hom_ext _ _ rfl (smul_zero k).symm)⟩
  have : (inr Φ Φ').Linear K := ⟨fun f k => Comma.hom_ext _ _ rfl (Comma.hom_ext _ _ (smul_zero k).symm (smul_zero k).symm)⟩
  refine ⟨⟨⟨(euler Φ Φ').Sections, .ofRank (inl Φ Φ' ⋙ H) rank_inl, .ofRank (inr Φ Φ' ⋙ H) rank_inr⟩, app Φ Φ', app_natural⟩, fun {V P Q} p q c h => ?_⟩
  refine le_trans ?_ (rank_comp_le_right ((H).map (toLeft Φ' p)) _)
  refine le_trans ?_ (congrArg rank (toLeft_app p q)).ge
  have := (le_len _).trans <| le_rank (c := len P - c) (toRight p q) fun Y i _ w => by
    have a := len_left_le q i (congrArg CommaMorphism.left w)
    have e : i.right.left ≫ p = Y.right.hom ≫ Φ.map i.right.right := i.right.w
    have b : _ ≤ len P := len_add_rank_le i.right.left (p ≫ cokernel.π (Φ.map i.right.right)) (by rw [reassoc_of% e]; simp)
    unfold nu; linarith [h i.right.right inferInstance]
  simp only [nu] at this; linarith

end

end FormsAsCovers.Hall.Glue
