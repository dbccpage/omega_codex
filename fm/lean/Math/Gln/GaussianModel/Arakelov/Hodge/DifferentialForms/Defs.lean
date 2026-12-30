import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.ExteriorDerivative
import Gln.GaussianModel.Varieties.BlockProducts

noncomputable section
namespace Arakelov.Hodge
open ComplexConjugate Ext Filter Topology GaussianVarieties
open scoped ContDiff
variable (S : Blocks) {T U : Blocks}

abbrev AmbientAffineSpace := S.Var → ℂ

def opens : Set (AmbientAffineSpace S) := {x | ∀ i, ∃ j, x ⟨i, j⟩ ≠ 0}

def locus : Set (AmbientAffineSpace S) := {x ∈ opens S | ∀ f ∈ S.ideal ℂ, f.eval x = 0}

def tangent (x : AmbientAffineSpace S) : Set (AmbientAffineSpace S) := {v | ∀ f ∈ S.ideal ℂ, fderiv ℂ (f.eval ·) x v = 0}

abbrev Ambient := AmbientAffineSpace S → Ext (AmbientAffineSpace S)

def null : Ideal (Ambient S) where
  carrier := {α | ∀ x ∈ locus S, α x ∈ Ext.null (tangent S x)}
  zero_mem' _ _ := zero_mem _
  add_mem' a b x m := add_mem (a x m) (b x m)
  smul_mem' _ _ a x m := (mul_null _ (a x m)).2

instance : (null S).IsTwoSided := ⟨fun _ a x m => (mul_null _ (a x m)).1⟩

def Form := Ambient S ⧸ null S deriving Ring, Algebra ℂ

variable {S}

def res : Ambient S →ₐ[ℂ] Form S := Ideal.Quotient.mkₐ ℂ _

theorem res_surjective : Function.Surjective (res (S := S)) := Ideal.Quotient.mk_surjective

theorem res_eq {α β : Ambient S} : res α = res β ↔ ∀ x ∈ locus S, ∀ l, (∀ v ∈ l, v ∈ tangent S x) → pair l (α x) = pair l (β x) :=
  Ideal.Quotient.eq.trans (forall₂_congr fun _ _ => by simp [mem_null, sub_eq_zero])

theorem res_congr {α β : Ambient S} (h : ∀ x ∈ locus S, α x = β x) : res α = res β := res_eq.2 fun x m _ _ => by rw [h x m]

def torus (t : S.ι → ℂ) : AmbientAffineSpace S →L[ℂ] AmbientAffineSpace S := .mul ℂ _ (t ·.1)

@[simp] theorem torus_apply (t) (x : AmbientAffineSpace S) (s) : torus t x s = t s.1 * x s := rfl

structure Smooth (f : AmbientAffineSpace S → ℂ) : Prop where
  near : ∀ x ∈ locus S, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y
  invariant {t} : (∀ i, t i ≠ 0) → ∀ x, f (torus t x) = f x

inductive Basic : Ambient S → Prop
  | fn {f} : Smooth f → Basic (fn f)
  | df {f} : Smooth f → Basic fun x => ι (fderiv ℝ f x)
  | add {α β} : Basic α → Basic β → Basic (α + β)
  | mul {α β} : Basic α → Basic β → Basic (α * β)

variable {f g : AmbientAffineSpace S → ℂ} {α β : Ambient S} {x : AmbientAffineSpace S}

namespace Smooth

theorem smooth (h : Smooth f) (m : x ∈ locus S) : ContDiffAt ℝ ∞ f x := (h.near x m).self_of_nhds

theorem const (c : ℂ) : Smooth fun _ : AmbientAffineSpace S => c := ⟨by simp [contDiffAt_const], by simp⟩

theorem add (a : Smooth f) (b : Smooth g) : Smooth (f + g) :=
  ⟨fun x m => ((a.1 x m).and (b.1 x m)).mono fun _ h => h.1.add h.2, fun n x => congr($(a.2 n x) + $(b.2 n x))⟩

theorem mul (a : Smooth f) (b : Smooth g) : Smooth (f * g) :=
  ⟨fun x m => ((a.1 x m).and (b.1 x m)).mono fun _ h => h.1.mul h.2, fun n x => congr($(a.2 n x) * $(b.2 n x))⟩

theorem comp (a : Smooth f) (L : ℂ →L[ℝ] ℂ) : Smooth (L ∘ f) := ⟨fun x m => (a.1 x m).mono L.contDiff.comp_contDiffAt, fun n x => congrArg L (a.2 n x)⟩

theorem inv (a : Smooth f) (n : ∀ x ∈ locus S, f x ≠ 0) : Smooth f⁻¹ :=
  ⟨fun x m => ((a.1 x m).and ((a.smooth m).continuousAt.eventually_ne (n x m))).mono fun _ h => h.1.inv h.2, fun n x => congr($(a.2 n x)⁻¹)⟩

end Smooth

variable (S) in
def smooths : StarSubalgebra ℂ (AmbientAffineSpace S → ℂ) where
  carrier := {f | Smooth f}
  add_mem' := .add
  mul_mem' := .mul
  algebraMap_mem' := .const
  star_mem' h := h.comp Complex.conjCLE.toContinuousLinearMap

namespace Basic

theorem const (c : ℂ) : Basic (algebraMap ℂ (Ambient S) c) := .fn (.const c)

theorem zero : Basic (0 : Ambient S) := by simpa using const (S := S) 0

theorem smul (h : Basic α) (c : ℂ) : Basic (c • α) := Algebra.smul_def c α ▸ (const c).mul h

theorem sum {κ : Type} {s : Finset κ} {α : κ → Ambient S} (h : ∀ k, Basic (α k)) : Basic (∑ k ∈ s, α k) := s.sum_induction _ Basic (fun _ _ => add) zero fun k _ => h k

theorem near (h : Basic α) (m : x ∈ locus S) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ α y := by
  induction h with
  | fn h => exact (h.1 x m).mono fun _ => smooth_fn
  | df h => exact (h.1 x m).mono fun _ h => smooth_ι (h.fderiv_right le_rfl)
  | add _ _ a b => exact (a.and b).mono fun _ h => h.1.add h.2
  | mul _ _ a b => exact (a.and b).mono fun _ h => h.1.mul h.2

theorem smooth (h : Basic α) (m : x ∈ locus S) : ContDiffAt ℝ ∞ α x := (h.near m).self_of_nhds

theorem scale (h : Basic α) (t : ℝ) : Basic fun x => Ext.scale t (α x) := by
  induction h with
  | fn h => convert fn h using 2; exact AlgHom.commutes ..
  | df h => simpa only [scale_ι] using! (df h).smul t
  | add _ _ a b => simpa using! a.add b
  | mul _ _ a b => simpa using! a.mul b

theorem par (h : Basic α) : Basic fun x => Ext.scale (-1) (α x) := by simpa using h.scale (-1)

theorem bar (h : Basic α) : Basic fun x => Ext.bar (α x) := by
  induction h with
  | fn h => convert fn (h.comp Complex.conjCLE.toContinuousLinearMap) using 2; simp [fn_apply]
  | df h => simpa only [bar_ι, ← ContinuousLinearEquiv.comp_fderiv] using! df (h.comp Complex.conjCLE.toContinuousLinearMap)
  | add _ _ a b => simpa using! a.add b
  | mul _ _ a b => simpa using! a.mul b

theorem d_add (a : Basic α) (b : Basic β) : res (d (α + β)) = res (d α) + res (d β) :=
  (res_congr fun _ m => Hodge.d_add (a.smooth m).diff (b.smooth m).diff).trans (map_add res (d α) (d β))

theorem d_mul (a : Basic α) (b : Basic β) : res (d (α * β)) = res (d α) * res β + res (fun x => Ext.scale (-1) (α x)) * res (d β) := by
  rw [← map_mul, ← map_mul, ← map_add]; exact res_congr fun _ m => Hodge.d_mul (a.smooth m).diff (b.smooth m).diff

end Basic

variable (S)

def basic : Subalgebra ℂ (Form S) := .map res { carrier := {α | Basic α}, add_mem' := .add, mul_mem' := .mul, algebraMap_mem' := .const }

def closed : Subalgebra ℂ (Form S) := .map res
  { carrier := {α | Basic α ∧ res (d α) = 0}
    add_mem' a b := ⟨a.1.add b.1, by rw [a.1.d_add b.1, a.2, b.2, add_zero]⟩
    mul_mem' a b := ⟨a.1.mul b.1, by simp [a.1.d_mul b.1, a.2, b.2]⟩
    algebraMap_mem' c := ⟨.const c, (res_congr fun _ _ => d_const _).trans res.map_zero⟩ }

def exact : Submodule ℂ (Form S) where
  carrier := {a | ∃ α, Basic α ∧ res (d α) = a}
  zero_mem' := ⟨0, .zero, (res_congr fun _ _ => d_const _).trans res.map_zero⟩
  add_mem' := fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, a.add b, e ▸ f ▸ a.d_add b⟩
  smul_mem' := fun c _ ⟨_, a, e⟩ => ⟨_, a.smul c, by rw [d_smul, map_smul, e]⟩

variable {S}

namespace Form

def comap (F : AmbientAffineSpace S → AmbientAffineSpace T) (L : AmbientAffineSpace S → AmbientAffineSpace S →L[ℝ] AmbientAffineSpace T) (h : ∀ x ∈ locus S, F x ∈ locus T ∧ Set.MapsTo (L x) (tangent S x) (tangent T (F x))) : Form T →ₐ[ℂ] Form S :=
  Ideal.quotientMapₐ (null S) (AlgHom.pi fun x => (Ext.map (L x)).comp (Pi.evalAlgHom ℂ _ (F x))) fun _ a x m => map_null _ (a _ (h x m).1) (h x m).2

def scale (z : ℂ) : Form S →ₐ[ℂ] Form S := comap id (fun _ => z • .id ℝ _) fun _ m => ⟨m, fun _ h f k => by simp [h f k]⟩

theorem scale_res (z) : scale z (res α) = res fun x => Ext.scale z (α x) := rfl

theorem exists_bar : ∃ b : Form S →ₗ⋆[ℂ] Form S, ∀ α, b (res α) = res fun x => Ext.bar (α x) := by
  obtain ⟨b, h⟩ : ∃ b : Form S → Form S, ∀ α, b (res α) = res fun x => Ext.bar (α x) :=
    ⟨_, Function.FactorsThrough.extend_apply (fun _ _ e => by simpa [res_eq, (starRingEnd ℂ).injective.eq_iff] using e) id⟩
  refine ⟨⟨⟨b, res_surjective.forall₂.2 fun α β => ?_⟩, fun c => res_surjective.forall.2 fun α => ?_⟩, h⟩
  · simp only [← map_add res, h]; congr; ext; simp
  · simp only [← map_smul res, h]; congr; ext; simp

def bar : Form S →ₗ⋆[ℂ] Form S := exists_bar.choose

theorem bar_res : bar (res α) = res fun x => Ext.bar (α x) := exists_bar.choose_spec α

@[elab_as_elim, induction_eliminator] theorem induction {P : Form S → Prop} (res : ∀ α, P (res α)) (a) : P a := res_surjective.forall.2 res a

end Form

variable (S)

def type (p q : ℕ) : Submodule ℂ (Form S) := ⨅ z : ℂ, Module.End.eigenspace (Form.scale z).toLinearMap (z ^ p * conj z ^ q)

def charge (m : ℤ) : Submodule ℂ (Form S) := ⨅ (z : ℂ) (_ : ‖z‖ = 1), Module.End.eigenspace (Form.scale z).toLinearMap (z ^ m)

variable {S}

theorem mem_type {p q a} : a ∈ type S p q ↔ ∀ z, Form.scale z a = (z ^ p * conj z ^ q) • a := by simp [type]

theorem mem_charge {m a} : a ∈ charge S m ↔ ∀ z, ‖z‖ = 1 → Form.scale z a = z ^ m • a := by simp [charge]

structure IsMap (e : ℂ → ℂ) (F : AmbientAffineSpace S → AmbientAffineSpace T) : Prop where
  smooth : ContDiff ℝ ∞ F
  linear (x z v) : fderiv ℝ F x (z • v) = e z • fderiv ℝ F x v
  homogeneous {t} : (∀ i, t i ≠ 0) → ∃ s, (∀ i, s i ≠ 0) ∧ ∀ x, F (torus t x) = torus s (F x)
  maps : ∀ x ∈ locus S, F x ∈ locus T ∧ Set.MapsTo (fderiv ℝ F x) (tangent S x) (tangent T (F x))

def IsMap.pull {e} {F : AmbientAffineSpace S → AmbientAffineSpace T} (h : IsMap e F) : Form T →ₐ[ℂ] Form S := Form.comap F _ h.maps

theorem IsMap.pull_res {e} {F : AmbientAffineSpace T → AmbientAffineSpace S} (h : IsMap e F) : h.pull (res α) = res (Hodge.pull F α) := rfl

structure IsCurrent (c : Form S →ₗ[ℂ] ℂ) : Prop where
  closed : ∀ a ∈ exact S, c a = 0
  bounded : ∀ a ∈ basic S, ∃ C, ∀ f, Smooth f → (∀ x ∈ locus S, ‖f x‖ ≤ 1) → ‖c (res (fn f) * a)‖ ≤ C

def ddc (f : AmbientAffineSpace S → ℂ) : Form S := (Complex.I / (2 * Real.pi)) • res (d (del .I f))

def fubini (i : S.ι) : Form S := ddc fun x => (Real.log (∑ j, ‖x ⟨i, j⟩‖ ^ 2) / 2 : ℝ)

end Arakelov.Hodge
