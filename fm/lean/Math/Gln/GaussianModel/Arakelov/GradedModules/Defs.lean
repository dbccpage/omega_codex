import Gln.GaussianModel.Varieties.Jets.RelativeLength
import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section
namespace Arakelov
open Finset RamanujanBound Function
open QuaternionForms (Gauge)
open scoped ENNReal

structure Graded (G A : Type) [AddCommGroup G] [Ring A] where
  deg : G → AddSubgroup A
  one_mem : 1 ∈ deg 0
  mul_mem' {a b : G} {f g : A} : f ∈ deg a → g ∈ deg b → f * g ∈ deg (a + b)

namespace Graded
variable {G G' A A' Λ σ : Type} [AddCommGroup G] [AddCommGroup G'] [Ring A] [Ring A'] [Ring Λ] {𝒜 : Graded G A} {𝒜' : Graded G' A'}
  {r : ℕ} {a b c e : G} {f g : A}

macro "degrees" : tactic => `(tactic| first | rfl | (simp; done) | abel1 | module | (simp; abel1))

theorem cast (h : f ∈ 𝒜.deg a) (k : a = b := by degrees) : f ∈ 𝒜.deg b := k ▸ h

theorem mul_mem (h : f ∈ 𝒜.deg a) (h' : g ∈ 𝒜.deg b) (k : a + b = c := by degrees) : f * g ∈ 𝒜.deg c := k ▸ 𝒜.mul_mem' h h'

theorem pow_mem (h : f ∈ 𝒜.deg a) (n : ℕ) : f ^ n ∈ 𝒜.deg (n • a) := by
  induction n with
  | zero => simpa using 𝒜.one_mem
  | succ n k => rw [pow_succ]; exact mul_mem k h

variable (𝒜 𝒜') in
structure Map where
  ring : A →+* A'
  deg : G →+ G'
  mem {a : G} {f : A} : f ∈ 𝒜.deg a → ring f ∈ 𝒜'.deg (deg a)

variable (𝒜 r) in
structure Axes where
  cone : AddSubmonoid G
  unit : G
  unit_mem : unit ∈ cone
  form : Fin (r + 1) → A
  mem (j) : form j ∈ 𝒜.deg unit
  central (j) (f : A) : Commute (form j) f

def Axes.window (x : 𝒜.Axes r) (m n : ℤ) : Set G := {a | a - m • x.unit ∈ x.cone ∧ n • x.unit - a ∈ x.cone}

abbrev Axes.ball (x : 𝒜.Axes r) (n : ℕ) : Set G := x.window (-n) n

def Axes.near (x : 𝒜.Axes r) (n : ℕ) (s : Set G) : Set G := {b | ∃ a ∈ s, ∃ i : ℤ, |i| ≤ n ∧ b = a + i • x.unit}

variable (𝒜 Λ) in
structure Mod where
  obj : G → Type
  [group (a : G) : AddCommGroup (obj a)]
  [module (a : G) : Module Λ (obj a)]
  act (a b : G) : A → obj a →ₗ[Λ] obj b
  act_of_notMem {a b : G} {f : A} : f ∉ 𝒜.deg (b - a) → ∀ m, act a b f m = 0
  act_one (a : G) (m) : act a a 1 m = m
  act_add {a b : G} {f g : A} : f ∈ 𝒜.deg (b - a) → g ∈ 𝒜.deg (b - a) → ∀ m, act a b (f + g) m = act a b f m + act a b g m
  act_act {a b c : G} {f g : A} : f ∈ 𝒜.deg (b - a) → g ∈ 𝒜.deg (c - b) → ∀ m, act b c g (act a b f m) = act a c (f * g) m

attribute [instance] Mod.group Mod.module
attribute [simp] Mod.act_one

instance : CoeFun (𝒜.Mod Λ) fun _ => G → Type := ⟨Mod.obj⟩

namespace Mod
variable (S T U : 𝒜.Mod Λ)

open Classical in
abbrev of (M : G → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module Λ (M a)] (act : ∀ a b f, f ∈ 𝒜.deg (b - a) → M a →ₗ[Λ] M b)
    (one : ∀ a h m, act a a 1 h m = m) (add : ∀ a b f g h k m, act a b (f + g) (add_mem h k) m = act a b f h m + act a b g k m)
    (mul : ∀ a b c f g h k l m, act b c g k (act a b f h m) = act a c (f * g) l m) : 𝒜.Mod Λ where
  obj := M
  act a b f := if h : _ then act a b f h else 0
  act_of_notMem h _ := by simp [h]
  act_one _ _ := by simp [𝒜.one_mem, one]
  act_add h k _ := by simp [h, k, add_mem h k, add]
  act_act {a _ c _ _} h k _ := by simp [h, k, mul _ _ _ _ _ h k (mul_mem h k), mul_mem (c := c - a) h k]

abbrev ofFamily {V : Type} [AddCommGroup V] [Module Λ V] (φ : Aᵐᵒᵖ →+* Module.End Λ V) (M : G → Submodule Λ V)
    (mem : ∀ a b, ∀ f ∈ 𝒜.deg (b - a), ∀ m ∈ M a, φ (.op f) m ∈ M b) : 𝒜.Mod Λ :=
  of (M ·) (fun a b f h => (φ (.op f)).restrict (mem a b f h)) (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff])

variable (𝒜) in
abbrev _root_.Arakelov.Graded.self : 𝒜.Mod ℤ := of (𝒜.deg ·)
  (fun a b f h => (AddMonoidHom.mk' (fun m : 𝒜.deg a => (⟨m * f, mul_mem m.2 h⟩ : 𝒜.deg b)) (by simp [add_mul])).toIntLinearMap)
  (by simp) (by simp [mul_add]) (by simp [mul_assoc])

abbrev comap (φ : 𝒜'.Map 𝒜) (d : G' → G := φ.deg) (h : ∀ a b, φ.deg (b - a) = d b - d a := by intros; degrees) : 𝒜'.Mod Λ :=
  of (T <| d ·) (fun _ _ f _ => T.act _ _ (φ.ring f)) (by simp)
    (fun _ _ _ _ p q m => by rw [map_add, T.act_add (cast (φ.mem p) (h ..)) (cast (φ.mem q) (h ..))])
    fun _ _ _ _ _ p q _ m => by rw [map_mul, T.act_act (cast (φ.mem p) (h ..)) (cast (φ.mem q) (h ..))]

abbrev twist (e : G) : 𝒜.Mod Λ where
  obj a := T (e + a)
  act _ _ := T.act _ _
  act_of_notMem h := T.act_of_notMem (by simpa)
  act_one _ := T.act_one _
  act_add h k := T.act_add (cast h) (cast k)
  act_act h k := T.act_act (cast h) (cast k)

abbrev prod : 𝒜.Mod Λ where
  obj a := S a × T a
  act a b f := (S.act a b f).prodMap (T.act a b f)
  act_of_notMem h := by simp [act_of_notMem _ h]
  act_one := by simp
  act_add h k := by simp [act_add _ h k]
  act_act h k := by simp [act_act _ h k]

abbrev pi {ι : Type} (T : ι → 𝒜.Mod Λ) : 𝒜.Mod Λ where
  obj a := ∀ i, T i a
  act a b f := .pi fun i => (T i).act a b f ∘ₗ .proj i
  act_of_notMem h _ := funext fun _ => act_of_notMem _ h _
  act_one _ _ := funext fun _ => act_one ..
  act_add h k _ := funext fun _ => act_add _ h k _
  act_act h k _ := funext fun _ => act_act _ h k _

@[ext] structure Hom where
  app (a : G) : S a →ₗ[Λ] T a
  comm (a b : G) (f : A) (m) : app b (S.act a b f m) = T.act a b f (app a m)

instance : CoeFun (S.Hom T) fun _ => ∀ a, S a →ₗ[Λ] T a := ⟨Hom.app⟩

@[ext] structure Sub where
  obj (a : G) : Submodule Λ (T a)
  mem {a : G} (b : G) (f : A) {m} : m ∈ obj a → T.act a b f m ∈ obj b

instance : CoeFun T.Sub fun _ => ∀ a, Submodule Λ (T a) := ⟨Sub.obj⟩

@[simps] protected def Hom.id : T.Hom T := ⟨fun _ => .id, fun _ _ _ _ => rfl⟩

variable {S T U}

@[simps] def Hom.of (φ : ∀ a, S a →ₗ[Λ] T a) (h : ∀ a b, ∀ f ∈ 𝒜.deg (b - a), ∀ m, φ b (S.act a b f m) = T.act a b f (φ a m)) : S.Hom T :=
  ⟨φ, fun a b f m => (em _).elim (h a b f · m) fun k => by simp [act_of_notMem _ k]⟩

@[simps] def Sub.of (I : ∀ a, Submodule Λ (T a)) (h : ∀ a b, ∀ f ∈ 𝒜.deg (b - a), ∀ m ∈ I a, T.act a b f m ∈ I b) : T.Sub :=
  ⟨I, fun {a} b f m i => (em _).elim (h a b f · m i) fun k => by simp [act_of_notMem _ k]⟩

@[simps] def Hom.comp (ψ : T.Hom U) (φ : S.Hom T) : S.Hom U := ⟨fun a => ψ a ∘ₗ φ a, by simp [Hom.comm]⟩

@[simps] def Hom.ker (φ : S.Hom T) : S.Sub := ⟨fun a => (φ a).ker, by simp +contextual [Hom.comm]⟩

@[simps] def Hom.range (φ : S.Hom T) : T.Sub := ⟨fun a => (φ a).range, fun _ _ _ ⟨_, h⟩ => ⟨_, h ▸ φ.comm ..⟩⟩

abbrev Sub.mod (I : T.Sub) : 𝒜.Mod Λ where
  obj a := I a
  act a b f := (T.act a b f).restrict fun _ => I.mem b f
  act_of_notMem h _ := Subtype.ext (T.act_of_notMem h _)
  act_one _ _ := Subtype.ext (T.act_one ..)
  act_add h k _ := Subtype.ext (T.act_add h k _)
  act_act h k _ := Subtype.ext (T.act_act h k _)

abbrev Sub.quot (I : T.Sub) : 𝒜.Mod Λ where
  obj a := T a ⧸ I a
  act a b f := (I a).mapQ (I b) (T.act a b f) fun _ => I.mem b f
  act_of_notMem h := (Submodule.Quotient.mk_surjective _).forall.2 (by simp [T.act_of_notMem h])
  act_one _ := (Submodule.Quotient.mk_surjective _).forall.2 (by simp)
  act_add h k := (Submodule.Quotient.mk_surjective _).forall.2 (by simp [T.act_add h k])
  act_act h k := (Submodule.Quotient.mk_surjective _).forall.2 (by simp [T.act_act h k])

@[simps] def Sub.incl (I : T.Sub) : I.mod.Hom T := ⟨fun a => (I a).subtype, fun _ _ _ _ => rfl⟩

@[simps] def Sub.proj (I : T.Sub) : T.Hom I.quot := ⟨fun a => (I a).mkQ, fun _ _ _ _ => rfl⟩

structure Short (φ : S.Hom T) (ψ : T.Hom U) (a : G) : Prop where
  injective : Injective (φ a)
  exact : Exact (φ a) (ψ a)
  surjective : Surjective (ψ a)

variable (T) [LinearOrder σ]

def koszul (s : σ → A) (d : Finset σ → G) : Module.End Λ (∀ U, T (d U)) :=
  .pi fun U => ∑ j ∈ U, Koszul.sign j U • T.act _ _ (s j) ∘ₗ .proj (U.erase j)

theorem koszul_apply (s : σ → A) (d m U) : T.koszul s d m U = ∑ j ∈ U, Koszul.sign j U • T.act _ (d U) (s j) (m (U.erase j)) := by
  simp [koszul]

def KoszulExact (s : σ → A) (d : Finset σ → G) : Prop := (T.koszul s d).ker ≤ (T.koszul s d).range

abbrev _root_.Arakelov.Graded.Axes.from (x : 𝒜.Axes r) (a : G) (U : Finset (Fin (r + 1))) : G := a + #U • x.unit

def Regular (x : 𝒜.Axes r) (W : Set G) : Prop := ∀ a ∈ W, T.KoszulExact x.form (x.from a)

def Kills (W : Set G) (e : G) (f : A) : Prop := ∀ a ∈ W, ∀ b, a + e = b → ∀ m, T.act a b f m = 0

variable (μ : Gauge Λ)

abbrev length (a : G) : ℝ≥0∞ := μ (⊤ : Submodule Λ (T a)) ⊥

protected def Finite (W : Set G) : Prop := ∀ a ∈ W, T.length μ a ≠ ⊤

def len (a : G) : ℝ := (T.length μ a).toReal

def count (c : G →₀ ℝ) (a : G) : ℝ := c.sum fun e t => t * T.len μ (a + e)

def size (W : Set G) : ℝ≥0∞ := ⨆ a ∈ W, T.length μ a

def homology (s : σ → A) (d : Finset σ → G) : ℝ≥0∞ := μ (T.koszul s d).ker (T.koszul s d).range

def defect (x : 𝒜.Axes r) (W : Set G) : ℝ≥0∞ := ⨆ a ∈ W, T.homology μ x.form (x.from a)

end Mod

def Axes.IsRegular (x : 𝒜.Axes r) : Prop := 𝒜.self.Regular x {a | a - x.unit ∈ x.cone}

structure Axes.Room (x : 𝒜.Axes r) (R : Type) [Ring R] where
  const : R →+* A
  const_mem (t) : const t ∈ 𝒜.deg 0
  copy : A →+* A
  copy_mem {a : G} {f : A} : f ∈ 𝒜.deg a → copy f ∈ 𝒜.deg a
  copy_form (j) : copy (x.form j) = x.form j
  commute (t) (f : A) : Commute (const t) (copy f)

@[simps] def Axes.Room.map {x : 𝒜.Axes r} {R : Type} [Ring R] (ρ : x.Room R) : 𝒜.Map 𝒜 := ⟨ρ.copy, .id G, ρ.copy_mem⟩

structure Axes.Room.Closed {x : 𝒜.Axes r} {R : Type} [Ring R] (ρ : x.Room R) (𝒦 : Set (𝒜.Mod Λ)) : Prop where
  pi {ι : Type} [Finite ι] {T : ι → 𝒜.Mod Λ} : (∀ i, T i ∈ 𝒦) → Mod.pi T ∈ 𝒦
  twist {T} (e : G) : T ∈ 𝒦 → T.twist e ∈ 𝒦
  copy {T} : T ∈ 𝒦 → T.comap ρ.map (·) ∈ 𝒦
  sub {S T} (φ : Mod.Hom S T) : (∀ a, Injective (φ a)) → T ∈ 𝒦 → S ∈ 𝒦
  quot {S T} (φ : Mod.Hom S T) : (∀ a, Surjective (φ a)) → S ∈ 𝒦 → T ∈ 𝒦

end Graded
end Arakelov
