import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Chart.Product
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Completion
open Shtuka₂ FiniteCoverTheory.Flags

@[ext] structure Lens (Ω Γ : Type) where
  get : Γ → Ω
  put : Ω → Γ → Γ
  get_put (a g) : get (put a g) = a := by simp
  put_get (g) : put (get g) g = g := by simp
  put_put (a b g) : put a (put b g) = put a g := by simp

namespace Lens
attribute [simp] get_put put_get put_put
variable {Ω Γ Λ Ω' Γ' : Type}

@[simps] def refl : Lens Ω Ω where
  get a := a
  put a _ := a

@[simps] def fst : Lens Ω (Ω × Γ) where
  get g := g.1
  put a g := (a, g.2)

@[simps] def snd : Lens Γ (Ω × Γ) where
  get g := g.2
  put a g := (g.1, a)

@[simps] def of (e : Ω ≃ Γ) : Lens Ω Γ where
  get g := e.symm g
  put a _ := e a

@[simps] def trans (l : Lens Ω Γ) (k : Lens Γ Λ) : Lens Ω Λ where
  get g := l.get (k.get g)
  put a g := k.put (l.put a (k.get g)) g

@[simps] def prod (l : Lens Ω Γ) (k : Lens Ω' Γ') : Lens (Ω × Ω') (Γ × Γ') where
  get g := (l.get g.1, k.get g.2)
  put a g := (l.put a.1 g.1, k.put a.2 g.2)

abbrev right (k : Lens Ω' Γ') : Lens (Ω × Ω') (Ω × Γ') := refl.prod k

abbrev Rest (l : Lens Ω Γ) : Type := Set.range fun g a => l.put a g

def split (l : Lens Ω Γ) : Ω × l.Rest ≃ Γ where
  toFun x := x.2.1 x.1
  invFun g := (l.get g, ⟨_, g, rfl⟩)
  left_inv := by rintro ⟨a, _, g, rfl⟩; simp
  right_inv := l.put_get

theorem lens_put_split (l : Lens Ω Γ) (a x) : l.put a (l.split x) = l.split (a, x.2) := by
  obtain ⟨b, _, g, rfl⟩ := x
  exact l.put_put ..

theorem get_split (l : Lens Ω Γ) (x) : l.get (l.split x) = x.1 := congrArg Prod.fst (l.split.symm_apply_apply x)

theorem finite [Finite Γ] [h : Nonempty Γ] (l : Lens Ω Γ) : Finite Ω :=
  .of_surjective l.get fun a => ⟨_, l.get_put a h.some⟩

variable {S T : System}

def sub (l : Lens Ω Γ) (X : S.L Ω) : S.L Γ := S.map l.split (S.inl l.Rest X)

theorem sub_apply (l : Lens Ω Γ) (X : S.L Ω) : l.sub (S := S) X = S.map l.split (S.inl l.Rest X) := rfl

def flag (l : Lens Ω Γ) (y : S.Flag Ω) : S.Flag Γ := FiniteCoverTheory.Flags.flagImage₂ l.sub y

variable [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] [Finite Λ] [Nonempty Λ] [Finite Ω'] [Nonempty Ω'] [Finite Γ']
  [Nonempty Γ'] (l : Lens Ω Γ) (X Y : S.L Ω) (y z : S.Flag Ω)

def factorFlagMap : GaussianFoundations.Flag.Map (S.L Ω) (S.L Γ) := ((S.mapM l.split).comp (S.inlFlagMap l.Rest)).copy l.sub rfl

@[simp] theorem coe_factorFlagMap : ⇑(l.factorFlagMap (S := S)) = l.sub := rfl

theorem flag_eq_map (y : S.Flag Ω) : l.flag y = GaussianFoundations.Flag.map y l.factorFlagMap := FiniteCoverTheory.Flags.flagImage_eq_map y l.factorFlagMap

variable (S) in
theorem embed : GaussianFoundations.Flag.Map.IsEmb (l.factorFlagMap (S := S)) := by
  rw [factorFlagMap, GaussianFoundations.Flag.Map.copy_eq]; exact (S.embed_map l.split).comp (S.embed_inl Ω l.Rest)

theorem sub_eq (e : Ω × Λ ≃ Γ) (h : ∀ a x, l.put a (e x) = e (a, x.2)) : l.sub X = S.map e (S.inl Λ X) := by
  inhabit Ω
  let f : Λ ≃ l.Rest := .ofBijective (fun t => ⟨fun a => e (a, t), e (default, t), funext fun a => h a _⟩)
    ⟨fun s t k => congrArg Prod.snd (e.injective (congrFun (congrArg Subtype.val k) default)), by
      rintro ⟨_, g, rfl⟩
      obtain ⟨x, rfl⟩ := e.surjective g
      exact ⟨x.2, Subtype.ext (funext fun a => (h a x).symm)⟩⟩
  rw [show e = ((Equiv.refl Ω).prodCongr f).trans l.split from Equiv.ext fun _ => rfl, S.map_trans, S.map_inl, S.map_refl, sub_apply]

theorem sub_of (e : Ω ≃ Γ) : (of e).sub X = S.map e X := by
  rw [sub_eq (Λ := Unit) _ X ((Equiv.prodPUnit Ω).trans e) fun _ _ => rfl, S.map_trans, S.unit]

@[simp] theorem sub_refl : refl.sub X = X := (sub_of X (.refl Ω)).trans (S.map_refl X)

theorem sub_fst : fst.sub X = S.inl Γ X := (sub_eq fst X (.refl _) fun _ _ => rfl).trans (S.map_refl _)

theorem sub_sub (k : Lens Γ Λ) : k.sub (l.sub X) = (l.trans k).sub X := by
  rw [sub_eq (l.trans k) X ((Equiv.prodAssoc Ω l.Rest k.Rest).symm.trans ((l.split.prodCongr (.refl _)).trans k.split))]
  · rw [← S.assoc, ← S.map_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans, S.map_trans, S.map_inl]
    rfl
  · intro a x
    simp [lens_put_split, get_split]

theorem sub_snd : snd.sub X = S.inr Γ X := by rw [Spaces.inr_apply, ← sub_of, ← sub_fst, sub_sub]; rfl

theorem hom_sub (f : S.Hom T) : f.sub (l.sub X) = l.sub (f.sub X) := by rw [sub_apply, f.sub_map, f.sub_inl, sub_apply]

@[simp] theorem len_sub : GaussianFoundations.rk (l.sub X) = GaussianFoundations.rk X := (l.embed S).rk_eq X

@[simp] theorem sub_top : l.sub (⊤ : S.L Ω) = ⊤ := l.factorFlagMap.top

@[simp] theorem sub_bot : l.sub (⊥ : S.L Ω) = ⊥ := l.factorFlagMap.bot

theorem sub_inf : l.sub (X ⊓ Y) = l.sub X ⊓ l.sub Y := (l.embed S).inf X Y

theorem sub_sup : l.sub (X ⊔ Y) = l.sub X ⊔ l.sub Y := (l.embed S).sup X Y

theorem flag_flag (k : Lens Γ Λ) : k.flag (l.flag y) = (l.trans k).flag y := by
  simp only [flag_eq_map]; exact GaussianFoundations.Flag.ext fun t => sub_sub l (y t) k

theorem flag_of (e : Ω ≃ Γ) : (of e).flag y = S.move e y := congrArg (FiniteCoverTheory.Flags.flagImage₂ · y) (funext fun X => sub_of X e)

@[simp] theorem flag_refl : refl.flag y = y := (flag_of y (.refl Ω)).trans (by simp)

theorem oplus_eq (w : S.Flag Γ) : S.oplus y w = (fst.flag y + snd.flag w) :=
  congrArg₂ (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd) (congrArg (FiniteCoverTheory.Flags.flagImage₂ · y) (funext fun X => (sub_fst X).symm))
    (congrArg (FiniteCoverTheory.Flags.flagImage₂ · w) (funext fun X => (sub_snd X).symm))

theorem hom_flag (f : S.Hom T) : f.flag (l.flag y) = l.flag (f.flag y) := GaussianFoundations.Flag.ext fun _ => by
  simp only [System.Hom.flag_eq_map, flag_eq_map, GaussianFoundations.Flag.map_apply, coe_factorFlagMap, System.Hom.coe_subFlagMap, hom_sub]

theorem step_flag (t : ℝ) : (l.flag y) t = l.sub (y t) := by rw [flag_eq_map]; rfl

@[simp] theorem flag_zero : l.flag (0 : S.Flag Ω) = 0 := (l.flag_eq_map _).trans (GaussianFoundations.Flag.map_zero _)

theorem oplus_zero : S.oplus y (0 : S.Flag Γ) = fst.flag y := by rw [oplus_eq, flag_zero, FiniteCoverTheory.Flags.coneAdd_zero₂]

theorem factor_flag_add : l.flag (y + z) = (l.flag y + l.flag z) := by
  simp only [flag_eq_map]; exact (l.embed S).map_add y z

theorem flag_shift (t : ℝ) : l.flag (GaussianFoundations.Flag.shift y t) = GaussianFoundations.Flag.shift (l.flag y) t := by
  simp only [flag_eq_map]; exact GaussianFoundations.Flag.map_shift y _ t

theorem flag_anchor (t : ℝ) : l.flag (GaussianFoundations.Flag.const t : S.Flag Ω) = GaussianFoundations.Flag.const t := by
  rw [← shift_origin, flag_shift, flag_zero, shift_origin]

theorem flag_dil (t : ℝ) : l.flag ((t : ℝ) • y) = ((t : ℝ) • l.flag y) := by
  simp only [flag_eq_map]; exact GaussianFoundations.Flag.map_smul y _ t

theorem flag_truncate (a b : ℝ) : l.flag (clip y a b) = clip (l.flag y) a b := by
  simp only [flag_eq_map]; exact map_clip l.factorFlagMap y a b

theorem flag_chord (t) : l.flag (chord y z t) = chord (l.flag y) (l.flag z) t := by simp only [chord, factor_flag_add, flag_dil]

theorem flag_inf : l.flag (y ⊓ z) = l.flag y ⊓ l.flag z := by
  simp only [flag_eq_map]; exact (l.embed S).map_inf y z

theorem flag_sup : l.flag (y ⊔ z) = l.flag y ⊔ l.flag z := by
  simp only [flag_eq_map]; exact (l.embed S).map_sup y z

@[simp] theorem dist_flag : dist (l.flag y) (l.flag z) = dist y z := by
  simp only [flag_eq_map]; exact (l.embed S).dist_map y z

@[simp] theorem pair_flag : GaussianFoundations.Flag.pair (l.flag y) (l.flag z) = GaussianFoundations.Flag.pair y z := by
  simp only [flag_eq_map]; exact (l.embed S).pair y z

@[simp] theorem size_flag : ‖l.flag y‖ = ‖y‖ := by
  simp only [flag_eq_map]; exact (l.embed S).norm y

@[simp] theorem len_flag : GaussianFoundations.Flag.mean (l.flag y) = GaussianFoundations.Flag.mean y := by
  simp only [flag_eq_map]; exact (l.embed S).mean y

theorem flag_oplus (k : Lens Ω' Γ') (w : S.Flag Ω') : (l.prod k).flag (S.oplus y w) = S.oplus (l.flag y) (k.flag w) := by
  simp only [oplus_eq, factor_flag_add, flag_flag]
  congr 2 <;> ext <;> simp

end Lens
end FiniteCoverTheory.DivisibilityMarkings.Completion
