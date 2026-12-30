import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter

structure Carrier (I : Index) where
  α : I → Type
  [group : ∀ i, AddCommGroup (α i)]
  J : I → Type
  [fintype : ∀ i, Fintype (J i)]
  tame : I.Tame fun i => Fintype.card (J i)
  coord (i) : α i ≃+ (J i → ℤ)

attribute [instance] Carrier.group Carrier.fintype

variable {I : Index}

namespace Carrier

instance : CoeFun (Carrier I) fun _ => I → Type := ⟨α⟩

abbrev int (I : Index) : Carrier I where
  α _ := ℤ
  J _ := Unit
  tame := I.tame_const _
  coord _ := (AddEquiv.funUnique Unit ℤ).symm

abbrev prod (A B : Carrier I) : Carrier I where
  α i := A i × B i
  J i := A.J i ⊕ B.J i
  tame := by simpa using A.tame.add B.tame
  coord i := ((A.coord i).prodCongr (B.coord i)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℤ ℤ).symm.toAddEquiv

abbrev pow (A : Carrier I) (n : I.N) : Carrier I where
  α i := Fin (n.out i) → A i
  J i := Fin (n.out i) × A.J i
  tame := by simpa using n.is_out.tame.mul A.tame
  coord i := (AddEquiv.piCongrRight fun _ => A.coord i).trans (LinearEquiv.curry ℤ ℤ _ _).symm.toAddEquiv

def Short (A : Carrier I) (x : ∀ i, A i) : Prop := ∃ N, I.Short N ∧ ∀ᶠ i in I.𝒰, ∀ j, |A.coord i (x i) j| ≤ N i

namespace Short
variable {A B : Carrier I} {x x' : ∀ i, A i}

theorem of_coord (h : A.Short x) {y : ∀ i, B i}
    (le : ∀ᶠ i in I.𝒰, ∀ k, B.coord i (y i) k = 0 ∨ ∃ j, B.coord i (y i) k = A.coord i (x i) j) : B.Short y := by
  obtain ⟨N, s, h⟩ := h
  refine ⟨_, s.abs, ?_⟩
  filter_upwards [h, le] with i h le k
  rcases le k with e | ⟨j, e⟩ <;> rw [e]
  · simp
  · exact (h j).trans (le_abs_self _)

protected theorem congr (h : A.Short x) (e : ∀ᶠ i in I.𝒰, x' i = x i) : A.Short x' :=
  h.of_coord (e.mono fun _ e k => .inr ⟨k, by rw [e]⟩)

protected theorem zero : A.Short fun _ => 0 := ⟨_, I.short_const 0, by simp⟩

protected theorem add (h : A.Short x) (k : A.Short x') : A.Short fun i => x i + x' i :=
  let ⟨_, s, h⟩ := h; let ⟨_, t, k⟩ := k
  ⟨_, s.add t, (h.and k).mono fun _ h j => by rw [map_add]; exact (abs_add_le _ _).trans (add_le_add (h.1 j) (h.2 j))⟩

protected theorem smul (h : A.Short x) {N : I → ℤ} (t : I.Short N) : A.Short fun i => N i • x i :=
  let ⟨_, s, h⟩ := h
  ⟨_, t.abs.mul s, h.mono fun _ h j => by
    rw [map_zsmul, Pi.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)⟩

protected theorem prod (h : A.Short x) {y : ∀ i, B i} (k : B.Short y) : (A.prod B).Short fun i => (x i, y i) :=
  let ⟨_, s, h⟩ := h; let ⟨_, t, k⟩ := k
  ⟨_, s.abs.add t.abs, (h.and k).mono fun _ h => Sum.rec
    (fun j => le_add_of_le_of_nonneg ((h.1 j).trans (le_abs_self _)) (abs_nonneg _))
    fun j => le_add_of_nonneg_of_le (abs_nonneg _) ((h.2 j).trans (le_abs_self _))⟩

end Short

theorem short_int {x : I → ℤ} : (int I).Short x ↔ I.Short x :=
  ⟨fun ⟨_, s, h⟩ => s.mono (h.mono fun _ h => (h ()).trans (le_abs_self _)), fun h => ⟨_, h.abs, .of_forall fun _ _ => le_rfl⟩⟩

theorem pow_coord (A : Carrier I) (n i x j) : (A.pow n).coord i x j = A.coord i (x j.1) j.2 := rfl

structure Hom (A B : Carrier I) where
  out : ∀ i, A i →+ B i
  short {x} : A.Short x → B.Short fun i => out i (x i)

namespace Hom
variable {A B C : Carrier I}

instance : Plots I (A.Hom B) := .induced (X := I.Seq fun i => A i →+ B i) out

protected def id (A : Carrier I) : A.Hom A := ⟨fun _ => .id _, id⟩
def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C := ⟨fun i => (g.out i).comp (f.out i), fun h => g.short (f.short h)⟩
instance : Glues (A.Hom B) := .induced (Y := I.Seq fun i => A i →+ B i) out
instance instZero : Zero (A.Hom B) := ⟨fun _ => 0, fun _ => .zero⟩
instance instAdd : Add (A.Hom B) := ⟨fun f g => ⟨fun i => f.out i + g.out i, fun h => (f.short h).add (g.short h)⟩⟩
instance : SMul I.Z (A.Hom B) := ⟨fun N f => ⟨fun i => N.out i • f.out i, fun h => (f.short h).smul N.short⟩⟩

def fst (A B : Carrier I) : (A.prod B).Hom A :=
  ⟨fun _ => .fst _ _, fun h => h.of_coord (.of_forall fun _ k => .inr ⟨.inl k, rfl⟩)⟩

def snd (A B : Carrier I) : (A.prod B).Hom B :=
  ⟨fun _ => .snd _ _, fun h => h.of_coord (.of_forall fun _ k => .inr ⟨.inr k, rfl⟩)⟩

protected def prod (f : A.Hom B) (g : A.Hom C) : A.Hom (B.prod C) :=
  ⟨fun i => (f.out i).prod (g.out i), fun h => (f.short h).prod (g.short h)⟩

def eval (A : Carrier I) (n j : I.N) : (A.pow n).Hom A where
  out i := if h : j.out i < n.out i then Pi.evalAddMonoidHom (fun _ => A i) ⟨_, h⟩ else 0
  short h := h.of_coord <| .of_forall fun i k => by
    split_ifs with lt
    · exact .inr ⟨(⟨_, lt⟩, k), rfl⟩
    · simp

def single (A : Carrier I) (n j : I.N) : A.Hom (A.pow n) where
  out i := if h : j.out i < n.out i then AddMonoidHom.single (fun _ => A i) ⟨_, h⟩ else 0
  short h := h.of_coord <| .of_forall fun i k => by
    rw [pow_coord]
    split_ifs with lt
    · rw [AddMonoidHom.single_apply, Pi.single_apply]; split_ifs <;> simp
    · exact .inl (congrFun (map_zero (A.coord i)) _)

def proj (A : Carrier I) (j : ∀ i, Option (A.J i)) : A.Hom (int I) where
  out i := (j i).elim 0 fun k => (Pi.evalAddMonoidHom (fun _ => ℤ) k).comp (A.coord i).toAddMonoidHom
  short h := h.of_coord <| .of_forall fun i _ => by
    rcases j i with _ | k
    · exact .inl rfl
    · exact .inr ⟨k, rfl⟩

set_option quotPrecheck false in
local notation:80 f " ◃ " x:81 => @DFunLike.coe (no_index _) (no_index _) (no_index _) AddMonoidHom.instFunLike f x

@[simp] theorem id_out (i) (x : A i) : (Hom.id A).out i ◃ x = x := rfl
@[simp] theorem comp_out (g : B.Hom C) (f : A.Hom B) (i x) : (g.comp f).out i ◃ x = g.out i (f.out i x) := rfl
@[simp] theorem zero_out (i x) : (0 : A.Hom B).out i ◃ x = 0 := rfl
@[simp] theorem add_out (f g : A.Hom B) (i x) : (f + g).out i ◃ x = f.out i x + g.out i x := rfl
@[simp] theorem smul_out (N : I.Z) (f : A.Hom B) (i x) : (N • f).out i ◃ x = N.out i • f.out i x := rfl
@[simp] theorem fst_out (i) (x : A i × B i) : (fst A B).out i ◃ x = x.1 := rfl
@[simp] theorem snd_out (i) (x : A i × B i) : (snd A B).out i ◃ x = x.2 := rfl
@[simp] theorem prod_out (f : A.Hom B) (g : A.Hom C) (i x) : (f.prod g).out i ◃ x = (f.out i x, g.out i x) := rfl

theorem eval_out {n j : I.N} {i} (h : j.out i < n.out i) (x) : (eval A n j).out i ◃ x = x ⟨_, h⟩ := by simp [eval, h]

theorem single_out {n j : I.N} {i} (h : j.out i < n.out i) (x) : (single A n j).out i ◃ x = Pi.single ⟨_, h⟩ x := by
  simp [single, h]

theorem proj_out (j i) (x : A i) : (proj A j).out i ◃ x = (j i).elim 0 (A.coord i x) := by
  simp only [proj]; cases j i <;> rfl

end Hom

structure Widths (A : Carrier I) where
  out : ∀ i, A.J i → ℝ
  tame : ∃ t, I.Tame t ∧ ∀ i j, |out i j| ≤ t i

instance {A : Carrier I} : Zero A.Widths := ⟨fun _ _ => 0, _, I.tame_const 0, by simp⟩

def Widths.val {A : Carrier I} (w : A.Widths) (j : ∀ i, Option (A.J i)) : I.K := I.st fun i => (j i).elim 0 (w.out i)

end Carrier

structure Elements (I : Index) where
  E : Carrier I → Type 1
  [group : ∀ A, AddCommGroup (E A)]
  hom {A B : Carrier I} : A.Hom B → E A →+ E B
  hom_id {A} (x : E A) : hom (.id A) x = x
  hom_comp {A B C : Carrier I} (g : B.Hom C) (f : A.Hom B) (x) : hom (g.comp f) x = hom g (hom f x)
  hom_add {A B : Carrier I} (f g : A.Hom B) (x) : hom (f + g) x = hom f x + hom g x
  hom_congr {A B : Carrier I} {f g : A.Hom B} : (∀ᶠ i in I.𝒰, f.out i = g.out i) → hom f = hom g

attribute [instance] Elements.group

variable {A B : Carrier I} {F : Elements I}

@[coe] def Carrier.Hom.app (f : A.Hom B) {F : Elements I} (x : F.E A) : F.E B := F.hom f x

instance : CoeFun (A.Hom B) fun _ => ∀ {F : Elements I}, F.E A → F.E B := ⟨Carrier.Hom.app⟩
instance : SMul I.Z (F.E A) := ⟨fun N x => (N • Carrier.Hom.id A) x⟩

theorem Elements.smul_def (N : I.Z) (x : F.E A) : N • x = (N • Carrier.Hom.id A) x := rfl

theorem Carrier.Hom.app_congr {f g : A.Hom B} (h : ∀ᶠ i in I.𝒰, ∀ x, f.out i x = g.out i x) (x : F.E A) : f x = g x :=
  DFunLike.congr_fun (F.hom_congr (h.mono fun _ h => AddMonoidHom.ext h)) x

instance : Module I.Z (F.E A) := .ofMinimalAxioms (fun _ => map_add (F.hom _))
  (fun M N x => (Carrier.Hom.app_congr ((M.out_add N).mono fun i h y => by simp [h, add_zsmul]) x).trans (F.hom_add _ _ x))
  (fun M N x => (Carrier.Hom.app_congr ((M.out_mul N).mono fun i h y => by
    simp only [Carrier.Hom.smul_out, Carrier.Hom.comp_out, Carrier.Hom.id_out, h, mul_zsmul]) x).trans (F.hom_comp _ _ x))
  fun x => (Carrier.Hom.app_congr ((Index.Z.out_one I).mono fun i h y => by simp [h]) x).trans (F.hom_id x)

def Carrier.shorts (A : Carrier I) : AddSubgroup (∀ i, A i) where
  carrier := {x | A.Short x}
  zero_mem' := .zero
  add_mem' := .add
  neg_mem' h := (Carrier.Short.smul h (I.short_const (-1))).congr (by simp)

def Carrier.nulls (A : Carrier I) : AddSubgroup A.shorts where
  carrier := {x | ∀ᶠ i in I.𝒰, x.1 i = 0}
  zero_mem' := .of_forall fun _ => rfl
  add_mem' h k := (Eventually.and h k).mono fun _ h => by simp [h.1, h.2]
  neg_mem' h := Eventually.mono h fun _ h => by simp [h]

private theorem mk_eq {x y : A.shorts} : (x : A.shorts ⧸ A.nulls) = y ↔ ∀ᶠ i in I.𝒰, x.1 i = y.1 i :=
  QuotientAddGroup.eq.trans (eventually_congr (.of_forall fun _ => neg_add_eq_zero))

private def onPoints (f : A.Hom B) : A.shorts ⧸ A.nulls →+ B.shorts ⧸ B.nulls :=
  QuotientAddGroup.map _ _ (.mk' (fun x => ⟨_, f.short x.2⟩) fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _))
    fun _ h => Eventually.mono h fun i h => (congrArg (f.out i) h).trans (map_zero _)

def points (I : Index) : Elements I where
  E A := ULift (A.shorts ⧸ A.nulls)
  hom f := .mk' (fun x => ⟨onPoints f x.down⟩) fun _ _ => congrArg ULift.up (map_add _ _ _)
  hom_id := by rintro A ⟨⟨x⟩⟩; rfl
  hom_comp := by rintro A B C g f ⟨⟨x⟩⟩; rfl
  hom_add := by rintro A B f g ⟨⟨x⟩⟩; rfl
  hom_congr h := AddMonoidHom.ext <| by
    rintro ⟨⟨x⟩⟩
    exact congrArg ULift.up (mk_eq.2 (h.mono fun i h => by exact DFunLike.congr_fun h (x.1 i)))

abbrev Point (A : Carrier I) := (points I).E A

def Elements.E.out (α : Point A) : ∀ i, A i := (ULift.down α).out.1

instance : Plots I (Point A) := .induced (X := I.Seq A) Elements.E.out
instance : Glues (Point A) := .induced (Y := I.Seq A) Elements.E.out

namespace Point

def of (x : ∀ i, A i) (h : A.Short x) : Point A := ⟨QuotientAddGroup.mk ⟨x, h⟩⟩

theorem short (α : Point A) : A.Short α.out := (ULift.down α).out.2
theorem of_out (α : Point A) : of α.out (short α) = α := congrArg ULift.up (QuotientAddGroup.out_eq' _)
theorem out_of {x : ∀ i, A i} (h) : ∀ᶠ i in I.𝒰, (of x h).out i = x i := (mk_eq (y := ⟨x, h⟩)).1 (QuotientAddGroup.out_eq' _)

theorem eq_iff_out {α α' : Point A} : α = α' ↔ ∀ᶠ i in I.𝒰, α.out i = α'.out i :=
  ⟨fun h => by simp [h], fun h => (of_out α).symm.trans (.trans (congrArg ULift.up (mk_eq.2 h)) (of_out α'))⟩

theorem out_zero (A : Carrier I) : ∀ᶠ i in I.𝒰, (0 : Point A).out i = 0 := out_of .zero

theorem out_add (α α' : Point A) : ∀ᶠ i in I.𝒰, (α + α').out i = α.out i + α'.out i := by
  have : α + α' = of _ ((short α).add (short α')) := (congrArg₂ (· + ·) (of_out α) (of_out α')).symm
  exact this ▸ out_of _

theorem out_app (f : A.Hom B) (α : Point A) : ∀ᶠ i in I.𝒰, (f α).out i = f.out i (α.out i) := by
  have : f α = of _ (f.short (short α)) := (congrArg (f ·) (of_out α)).symm
  exact this ▸ out_of _

attribute [irreducible] of Elements.E.out points

theorem out_smul (N : I.Z) (α : Point A) : ∀ᶠ i in I.𝒰, (N • α).out i = N.out i • α.out i := by
  simpa only [Elements.smul_def, Carrier.Hom.smul_out, Carrier.Hom.id_out] using out_app (N • Carrier.Hom.id A) α

end Point

def Elements.E.hom (α : Point A) : (Carrier.int I).Hom A :=
  ⟨fun i => zmultiplesHom (A i) (α.out i), fun h => (Point.short α).smul (Carrier.short_int.1 h)⟩

@[simp] theorem Point.hom_out (α : Point A) (i) (x : ℤ) :
    @DFunLike.coe (no_index _) (no_index _) (no_index _) AddMonoidHom.instFunLike (α.hom.out i) x = x • α.out i := rfl

end FiniteCoverTheory.DivisibilityMarkings
