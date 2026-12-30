import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Topology
open scoped ContDiff ComplexConjugate

variable {n : ℕ}

def tw : Bool → ℂ →+* ℂ
  | false => .id ℂ
  | true => starRingEnd ℂ

@[simp] lemma tw_false (z : ℂ) : tw false z = z := rfl
@[simp] lemma tw_true (z : ℂ) : tw true z = conj z := rfl

def idx : Bool → Period n → Idx n
  | false, a => .inl a
  | true, a => .inr a

@[simp] lemma idx_inj {e e' : Bool} {a b : Period n} : idx e a = idx e' b ↔ e = e' ∧ a = b := by
  cases e <;> cases e' <;> simp [idx]

section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E]
  [NormedSpace ℂ E] {F G : X → E} {x : X}

def wirtingerDeriv (e : Bool) (F : X → E) (x v : X) : E :=
  (2⁻¹ : ℂ) • (fderiv ℝ F x v - tw e Complex.I • fderiv ℝ F x (Complex.I • v))

lemma wirtinger_false_eq_dHol (v : X) : wirtingerDeriv false F x v = dHol F x v := rfl
lemma wirtinger_true_eq_dAnti (v : X) : wirtingerDeriv true F x v = dAnti F x v := by simp [wirtingerDeriv, dAnti]

lemma wirtingerDeriv_congr (h : F =ᶠ[𝓝 x] G) (e v) : wirtingerDeriv e F x v = wirtingerDeriv e G x v := by
  simp only [wirtingerDeriv, h.fderiv_eq]

lemma wirtingerDeriv_add (f : DifferentiableAt ℝ F x) (g : DifferentiableAt ℝ G x) (e v) :
    wirtingerDeriv e (fun y => F y + G y) x v = wirtingerDeriv e F x v + wirtingerDeriv e G x v := by
  simp only [wirtingerDeriv, fderiv_fun_add f g, add_apply]; module

lemma wirtinger_const_smul (f : DifferentiableAt ℝ F x) (c : ℂ) (e v) :
    wirtingerDeriv e (fun y => c • F y) x v = c • wirtingerDeriv e F x v := by
  simp only [wirtingerDeriv, fderiv_fun_const_smul f, smul_apply]; module

end

def dom (n : ℕ) : Set (Point n) := {x | x.2.1 ≠ 0 ∧ detAt x ≠ 0}

lemma contDiff_detAt : ContDiff ℝ ∞ (detAt (n := n)) := by
  unfold detAt; simp only [Matrix.det_apply', Matrix.of_apply]
  exact ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => by fun_prop)

lemma isOpen_dom : IsOpen (dom n) :=
  (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun contDiff_detAt.continuous continuous_const)

def Smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Point n → E) : Prop :=
  ∀ x ∈ dom n, ContDiffAt ℝ ∞ F x

lemma Smooth.diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Point n → E}
    (f : Smooth F) {x} (hx : x ∈ dom n) : DifferentiableAt ℝ F x :=
  (f x hx).differentiableAt (by simp)

lemma Smooth.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : Point n → E}
    (f : Smooth F) (h : ∀ x ∈ dom n, G x = F x) : Smooth G := fun x hx =>
  (f x hx).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_dom.mem_nhds hx) h)

lemma Smooth.smooth_wirtingerDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Point n → E}
    {X : Point n → Point n} (f : Smooth F) (h : Smooth X) (e : Bool) :
    Smooth fun x => wirtingerDeriv e F x (X x) := fun x hx => by
  have d : ContDiffAt ℝ ∞ (fderiv ℝ F) x := (f x hx).fderiv_right (by simp)
  exact ((d.clm_apply (h x hx)).sub
    ((d.clm_apply ((h x hx).const_smul Complex.I)).const_smul (tw e Complex.I))).const_smul (2⁻¹ : ℂ)

lemma wirtinger_congr_dom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : Point n → E}
    (h : ∀ x ∈ dom n, F x = G x) {x} (hx : x ∈ dom n) (e v) : wirtingerDeriv e F x v = wirtingerDeriv e G x v :=
  wirtingerDeriv_congr (Filter.eventually_of_mem (isOpen_dom.mem_nhds hx) h) e v

@[fun_prop] lemma contDiff_tw (e : Bool) {k} : ContDiff ℝ k fun z => tw e z := by
  cases e; exacts [contDiff_id, Complex.conjCLE.contDiff]

def coefs (n : ℕ) : Subalgebra ℂ (Point n → ℂ) where
  carrier := {h | Smooth h}
  mul_mem' a b x hx := (a x hx).mul (b x hx)
  add_mem' a b x hx := (a x hx).add (b x hx)
  algebraMap_mem' _ _ _ := contDiffAt_const

def Coef (n : ℕ) : Type := coefs n

instance : CommRing (Coef n) := inferInstanceAs (CommRing (coefs n))
instance : Algebra ℂ (Coef n) := inferInstanceAs (Algebra ℂ (coefs n))
instance : FunLike (Coef n) (Point n) ℂ := ⟨Subtype.val, Subtype.val_injective⟩

namespace Coef

def of (h : Point n → ℂ) (s : Smooth h) : Coef n := ⟨h, s⟩

variable (h k : Coef n) (x : Point n)

lemma smooth : Smooth h := Subtype.property h
@[simp] lemma of_apply (h : Point n → ℂ) (s) : of h s x = h x := rfl
@[simp] lemma zero_apply : (0 : Coef n) x = 0 := rfl
@[simp] lemma one_apply : (1 : Coef n) x = 1 := rfl
@[simp] lemma add_apply : (h + k) x = h x + k x := rfl
@[simp] lemma sub_apply : (h - k) x = h x - k x := rfl
@[simp] lemma neg_apply : (-h) x = -h x := rfl
@[simp] lemma mul_apply : (h * k) x = h x * k x := rfl
@[simp] lemma pow_apply (j : ℕ) : (h ^ j) x = h x ^ j := rfl
@[simp] lemma smul_apply (c : ℂ) : (c • h) x = c * h x := rfl
@[simp] lemma algebraMap_apply (c : ℂ) : algebraMap ℂ (Coef n) c x = c := rfl
@[simp] lemma sum_apply {ι} (s : Finset ι) (h : ι → Coef n) : (∑ i ∈ s, h i) x = ∑ i ∈ s, h i x :=
  map_sum (AddMonoidHom.mk' (fun h : Coef n => h x) fun _ _ => rfl) h s

def bar (e : Bool) : Coef n :=
  of (fun x => tw e (h x)) fun x hx => (contDiff_tw e).contDiffAt.comp x (h.smooth x hx)

@[simp] lemma bar_apply (e : Bool) : h.bar e x = tw e (h x) := rfl

end Coef

structure SmoothVectorField (n : ℕ) where
  toFun : Point n → Point n
  smooth : Smooth toFun

instance : CoeFun (SmoothVectorField n) fun _ => Point n → Point n := ⟨SmoothVectorField.toFun⟩

def Coef.der (h : Coef n) (e : Bool) (X : SmoothVectorField n) : Coef n :=
  .of (fun x => wirtingerDeriv e h x (X x)) (h.smooth.smooth_wirtingerDeriv X.smooth e)

lemma Coef.der_apply (h : Coef n) (e X x) : h.der e X x = wirtingerDeriv e h x (X x) := rfl

def smoothForms (n : ℕ) : Submodule ℂ (Point n → ExteriorFockSpace (Idx n)) where
  carrier := {W | Smooth W ∧ ∀ x ∉ dom n, W x = 0}
  zero_mem' := ⟨fun _ _ => contDiffAt_const, fun _ _ => rfl⟩
  add_mem' a b := ⟨fun x hx => (a.1 x hx).add (b.1 x hx), fun x hx => by simp [a.2 x hx, b.2 x hx]⟩
  smul_mem' c _ a := ⟨fun x hx => (a.1 x hx).const_smul c, fun x hx => by simp [a.2 x hx]⟩

def Forms (n : ℕ) : Type := smoothForms n

instance : AddCommGroup (Forms n) := inferInstanceAs (AddCommGroup (smoothForms n))
instance : Module ℂ (Forms n) := inferInstanceAs (Module ℂ (smoothForms n))
instance : FunLike (Forms n) (Point n) (ExteriorFockSpace (Idx n)) := ⟨Subtype.val, Subtype.val_injective⟩

namespace Forms

def of (F : Point n → ExteriorFockSpace (Idx n)) (s : Smooth F) : Forms n :=
  ⟨(dom n).indicator F, s.congr fun _ hx => Set.indicator_of_mem hx F,
    fun _ hx => Set.indicator_of_notMem hx F⟩

variable (W V : Forms n) (x : Point n)

lemma smooth : Smooth W := (Subtype.property W).1
lemma apply_of_notMem {x} (hx : x ∉ dom n) : W x = 0 := (Subtype.property W).2 x hx
lemma of_apply {F : Point n → ExteriorFockSpace (Idx n)} {s x} (hx : x ∈ dom n) : of F s x = F x :=
  Set.indicator_of_mem hx F
@[simp] lemma zero_apply : (0 : Forms n) x = 0 := rfl
@[simp] lemma add_apply : (W + V) x = W x + V x := rfl
@[simp] lemma sub_apply : (W - V) x = W x - V x := rfl
@[simp] lemma neg_apply : (-W) x = -W x := rfl
@[simp] lemma smul_apply (c : ℂ) : (c • W) x = c • W x := rfl
@[simp] lemma sum_apply {ι} (s : Finset ι) (W : ι → Forms n) : (∑ i ∈ s, W i) x = ∑ i ∈ s, W i x :=
  map_sum (AddMonoidHom.mk' (fun W : Forms n => W x) fun _ _ => rfl) W s

@[ext] lemma ext {W V : Forms n} (h : ∀ x ∈ dom n, W x = V x) : W = V :=
  DFunLike.ext _ _ fun x => by
    by_cases hx : x ∈ dom n
    exacts [h x hx, by rw [W.apply_of_notMem hx, V.apply_of_notMem hx]]

end Forms

abbrev FormOperator (n : ℕ) := Module.End ℂ (Forms n)

lemma FormOperator.ext {A B : FormOperator n} (h : ∀ W, ∀ x ∈ dom n, A W x = B W x) : A = B :=
  LinearMap.ext fun W => Forms.ext (h W)

def FormOperator.of (T : Forms n → Point n → ExteriorFockSpace (Idx n)) (s : ∀ W, Smooth (T W))
    (a : ∀ W V, ∀ x ∈ dom n, T (W + V) x = T W x + T V x)
    (m : ∀ (c : ℂ) W, ∀ x ∈ dom n, T (c • W) x = c • T W x) : FormOperator n where
  toFun W := .of (T W) (s W)
  map_add' W V := Forms.ext fun x hx => by simp [Forms.of_apply hx, a W V x hx]
  map_smul' c W := Forms.ext fun x hx => by simp [Forms.of_apply hx, m c W x hx]

lemma FormOperator.of_apply {T : Forms n → Point n → ExteriorFockSpace (Idx n)} {s a m W x} (hx : x ∈ dom n) :
    FormOperator.of T s a m W x = T W x := Forms.of_apply (s := s W) hx

def mul : Coef n →ₐ[ℂ] FormOperator n where
  toFun h := {
    toFun W := ⟨fun x => h x • W x, fun x hx => (h.smooth x hx).smul (W.smooth x hx),
      fun x hx => by simp [W.apply_of_notMem hx]⟩
    map_add' W V := Forms.ext fun x _ => smul_add (h x) (W x) (V x)
    map_smul' c W := Forms.ext fun x _ => smul_comm (h x) c (W x) }
  map_one' := FormOperator.ext fun W x _ => one_smul ℂ (W x)
  map_mul' h k := FormOperator.ext fun W x _ => mul_smul (h x) (k x) (W x)
  map_zero' := FormOperator.ext fun W x _ => zero_smul ℂ (W x)
  map_add' h k := FormOperator.ext fun W x _ => add_smul (h x) (k x) (W x)
  commutes' _ := rfl

@[simp] lemma mul_apply (h : Coef n) (W : Forms n) (x) : mul h W x = h x • W x := rfl

lemma mul_congr {h k : Coef n} (e : ∀ x ∈ dom n, h x = k x) : mul h = mul k :=
  FormOperator.ext fun W x hx => by simp [e x hx]

def cliff : (ExteriorFockSpace (Idx n) →L[ℂ] ExteriorFockSpace (Idx n)) →ₐ[ℂ] FormOperator n where
  toFun A := {
    toFun W := ⟨fun x => A (W x),
      fun x hx => (A.restrictScalars ℝ).contDiff.contDiffAt.comp x (W.smooth x hx),
      fun x hx => by simp [W.apply_of_notMem hx]⟩
    map_add' W V := Forms.ext fun x _ => A.map_add (W x) (V x)
    map_smul' c W := Forms.ext fun x _ => A.map_smul c (W x) }
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma cliff_apply (A) (W : Forms n) (x) : cliff A W x = A (W x) := rfl

def wd (e : Bool) (X : SmoothVectorField n) : FormOperator n :=
  .of (fun W x => wirtingerDeriv e W x (X x)) (fun W => W.smooth.smooth_wirtingerDeriv X.smooth e)
    (fun W V _ hx => wirtingerDeriv_add (W.smooth.diff hx) (V.smooth.diff hx) e _)
    (fun c W _ hx => wirtinger_const_smul (W.smooth.diff hx) c e _)

lemma wd_apply {x} (hx : x ∈ dom n) (e X) (W : Forms n) : wd e X W x = wirtingerDeriv e W x (X x) :=
  FormOperator.of_apply hx

end FormsAsCovers.Infinity.Newton
