import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FamilyDefs
noncomputable section
open CategoryTheory Function
open scoped Classical
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch
variable {p : ℕ} [Fact p.Prime] {I V M : Type} [SmallCategory I] [AddCommGroup M] {A : I → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)]

def when (c : Prop) : AddSubgroup M := if c then ⊤ else ⊥

@[simp] theorem mem_when {c : Prop} {a : M} : a ∈ when c ↔ c ∨ a = 0 := by by_cases h : c <;> simp [when, h]

theorem pair_when [Mean p M] {S : Set M} (h : MeanClosed p S) (c : Prop) : MeanPair p S (when c : AddSubgroup M) := by
  by_cases e : c
  exacts [.top h (by simp [when, e]), .bot h (by simp [e])]

structure IsSub (T : Act I V) (K : I → List V → Prop) : Prop where
  anti : ∀ i ⦃t s⦄, t ⊆ s → K i s → K i t
  act : ∀ {i j} (φ : i ⟶ j) s, K i s → K j (s.map (T.act φ))

theorem isSub_const (T : Act I V) (c : Prop) : IsSub T fun _ _ => c := ⟨fun _ _ _ _ => id, fun _ _ => id⟩

@[simps toAct toMeanDiagram sub null] def cells {T : Act I V} {ok bd} (X : MeanDiagram p A) (o : IsSub T ok) (b : IsSub T bd) : Fam p V A where
  toAct := T
  toMeanDiagram := X
  sub i s := when (ok i s)
  null i s := when (bd i s)
  sub_anti i _ _ _ l _ m := mem_when.2 ((mem_when.1 m).imp_left (o.anti i l))
  null_anti i _ _ _ l _ m := mem_when.2 ((mem_when.1 m).imp_left (b.anti i l))
  sub_act φ s _ _ m := mem_when.2 ((mem_when.1 m).imp (o.act φ s) (by simp +contextual))
  null_act φ s _ _ _ m := mem_when.2 ((mem_when.1 m).imp (b.act φ s) (by simp +contextual))
  pair i s _ := pair_when ⟨fun _ m => mem_when.2 ((mem_when.1 (m 0)).imp_right (mean_eq_zero 0))⟩ _

variable {H P Q J Y : Type} [Group H] [Group P] [Group Q] [MulAction P J] [MulAction P Y] [TopologicalSpace Y]

variable (J) in
structure SimplexObject (r : H →* P) where
  l : List J
  ne : l ≠ []

variable {r : H →* P}

@[ext] structure SimplexObject.Hom (x y : SimplexObject J r) where
  g : H
  sub : ∀ j ∈ x.l, r g • j ∈ y.l

instance : SmallCategory (SimplexObject J r) where
  Hom := SimplexObject.Hom
  id _ := ⟨1, by simp⟩
  comp φ ψ := ⟨ψ.g * φ.g, fun j m => by simpa [mul_smul] using ψ.sub _ (φ.sub j m)⟩
  id_comp _ := SimplexObject.Hom.ext (mul_one _)
  comp_id _ := SimplexObject.Hom.ext (one_mul _)
  assoc _ _ _ := SimplexObject.Hom.ext (mul_assoc ..).symm

@[simp] theorem SimplexObject.id_g (x : SimplexObject J r) : Hom.g (𝟙 x) = 1 := rfl
@[simp] theorem SimplexObject.comp_g {x y z : SimplexObject J r} (φ : x ⟶ y) (ψ : y ⟶ z) : (φ ≫ ψ).g = ψ.g * φ.g := rfl

variable (J r) in
abbrev SimplexObject.to (q : H →* Q) : SimplexObject J r ⥤ SingleObj Q where
  obj _ := SingleObj.star Q
  map φ := q φ.g
  map_id _ := q.map_one
  map_comp _ _ := q.map_mul _ _

variable (J r) in
abbrev SimplexObject.down : SimplexObject J r ⥤ SimplexObject J (.id P) where
  obj x := ⟨x.l, x.ne⟩
  map φ := ⟨r φ.g, φ.sub⟩
  map_id _ := Hom.ext r.map_one
  map_comp _ _ := Hom.ext (r.map_mul _ _)

variable (p P J) in
def simplex : Fam p J fun _ : SimplexObject J (.id P) => ZMod p :=
  cells (T := ⟨fun φ j => φ.g • j, by simp, by simp [mul_smul]⟩) (ok := fun x τ => τ ⊆ x.l) (.const p _ _)
    ⟨fun _ _ _ => List.Subset.trans, fun φ _ l => List.forall_mem_map.2 fun j m => φ.sub j (l m)⟩ (isSub_const _ False)

@[simp] theorem simplex_sub {x τ a} : a ∈ (simplex p P J).sub x τ ↔ τ ⊆ x.l ∨ a = 0 := mem_when
@[simp] theorem simplex_null {x τ a} : a ∈ (simplex p P J).null x τ ↔ a = 0 := mem_when.trans (by simp)
@[simp] theorem simplex_act {x y} (φ : x ⟶ y) : (simplex p P J).act φ = (φ.g • ·) := rfl
@[simp] theorem simplex_map {x y} (φ : x ⟶ y) (a) : (simplex p P J).map φ a = a := rfl

variable (P J Y) in
structure Cover where
  Z : J → Set Y
  clopen : ∀ j, IsClopen (Z j)
  smul : ∀ (g : P) j, ∀ y ∈ Z j, g • y ∈ Z (g • j)

namespace Cover
variable (C : Cover P J Y)

def MemAllCells (τ : List J) (y : Y) : Prop := ∀ j ∈ τ, y ∈ C.Z j

variable {C} in
theorem MemAllCells.hom {x x' : SimplexObject J r} {y} (h : C.MemAllCells x'.l y) (φ : x ⟶ x') : C.MemAllCells x.l ((r φ.g)⁻¹ • y) := fun j m => by
  simpa using C.smul (r φ.g)⁻¹ _ _ (h _ (φ.sub j m))

theorem lc_on (τ) : IsLocallyConstant (C.MemAllCells τ) := by
  have := τ.finite_toSet.isClopen_biInter fun j _ => C.clopen j
  simpa [comp_def, Set.boolIndicator, MemAllCells] using!
    ((IsLocallyConstant.iff_continuous _).2 ((continuous_boolIndicator_iff_isClopen _).2 this)).comp (· = true)

variable (p) in
def sec (τ : List J) : Submodule (ZMod p) (Y → ZMod p) where
  carrier := {f | IsLocallyConstant f ∧ ∀ y, ¬ C.MemAllCells τ y → f y = 0}
  zero_mem' := ⟨.const 0, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, by simp +contextual [a.2, b.2]⟩
  smul_mem' r _ a := ⟨a.1.comp (r * ·), by simp +contextual [a.2]⟩

instance (τ) : MeanClosed p (C.sec p τ : Set (Y → ZMod p)) := ⟨fun v m =>
  ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => (Filter.eventually_all.2 fun k => (m k).1.eventually_eq y).mono fun _ e => by simp [e],
    fun y n => (mean_apply v y).trans (mean_eq_zero 0 ((m 0).2 y n))⟩⟩

def cut (τ) (f : Y → ZMod p) (lc : IsLocallyConstant f) : C.sec p τ :=
  ⟨fun y => if C.MemAllCells τ y then f y else 0, (C.lc_on τ).comp₂ lc fun c a => if c then a else 0, fun _ n => if_neg n⟩

variable {C} in
theorem MemAllCells.cut {τ y} (h : C.MemAllCells τ y) (f : Y → ZMod p) (lc) : (C.cut τ f lc).1 y = f y := if_pos h

theorem ext {τ} {f g : C.sec p τ} (h : ∀ y, C.MemAllCells τ y → f.1 y = g.1 y) : f = g :=
  Subtype.ext (funext fun y => by_cases (h y) fun n => (f.2.2 y n).trans (g.2.2 y n).symm)

variable [ContinuousConstSMul P Y]

variable (p) in
def dg : MeanDiagram p fun x : SimplexObject J (.id P) => C.sec p x.l where
  map φ := .mk' (fun f => C.cut _ (fun y => f.1 (φ.g⁻¹ • y)) (f.2.1.comp_continuous (continuous_const_smul _))) fun _ _ => C.ext fun y h => by simp [h.cut]
  map_id _ _ := C.ext fun y h => by simp [h.cut]
  map_comp φ ψ _ := C.ext fun y h => by
    have k : C.MemAllCells _ (ψ.g⁻¹ • y) := h.hom ψ
    simp [h.cut, k.cut, mul_smul]
  isMean _ _ := C.ext fun y h => by simp [h.cut]

variable {C} in
theorem MemAllCells.map {x x' : SimplexObject J (.id P)} {y} (h : C.MemAllCells x'.l y) (φ : x ⟶ x') (f) : ((C.dg p).map φ f).1 y = f.1 (φ.g⁻¹ • y) := if_pos h

def val (x) (y : Y) : (C.dg p).cx.M x →ₗ[ZMod p] ZMod p := LinearMap.proj y ∘ₗ (C.sec p x.l).subtype

theorem val_ext {x} {f g : (C.dg p).cx.M x} (h : ∀ y, C.MemAllCells x.l y → C.val x y f = C.val x y g) : f = g := C.ext h

variable {C} in
theorem MemAllCells.val {x x' : SimplexObject J (.id P)} {y} (h : C.MemAllCells x'.l y) (φ : x ⟶ x') (f) : C.val x' y ((C.dg p).cx.map φ f) = C.val x (φ.g⁻¹ • y) f := if_pos h

end ArtinAllFields.SphereSpectrum.PoincareDuality₃.Cover
