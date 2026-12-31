import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.SmoothForms
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Topology Complex
open scoped ContDiff ComplexConjugate

@[simp] lemma tw_tw (e e' : Bool) (z : ℂ) : tw e (tw e' z) = tw (e != e') z := by
  cases e <;> cases e' <;> simp

@[simp] lemma tw_ofReal (e : Bool) (t : ℝ) : tw e t = t := by cases e <;> simp
@[simp] lemma norm_tw (e : Bool) (z : ℂ) : ‖tw e z‖ = ‖z‖ := by cases e <;> simp

section

variable {X E E' : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {F G : X → E} {x : X}

lemma clm_csmul (L : X →L[ℝ] E) (c : ℂ) (v : X) :
    L (c • v) = (c.re : ℂ) • L v + (c.im : ℂ) • L (I • v) := by
  conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
  simp

lemma wirtinger_smul_right (e) (c : ℂ) (v : X) : wirtingerDeriv e F x (c • v) = tw e c • wirtingerDeriv e F x v := by
  simp only [wirtingerDeriv]
  rw [smul_smul I, clm_csmul _ c, clm_csmul _ (I * c)]
  cases e <;> match_scalars <;> apply Complex.ext <;> simp <;> ring

lemma wirtinger_add_right (e) (v w : X) : wirtingerDeriv e F x (v + w) = wirtingerDeriv e F x v + wirtingerDeriv e F x w := by
  simp only [wirtingerDeriv, smul_add, map_add]; module

def wirtingerAddHom (e : Bool) (F : X → E) (x : X) : X →+ E := .mk' (wirtingerDeriv e F x) (wirtinger_add_right e)

@[simp] lemma wirtinger_zero_right (e) : wirtingerDeriv e F x 0 = 0 := map_zero (wirtingerAddHom e F x)
lemma wirtinger_neg_right (e v) : wirtingerDeriv e F x (-v) = -wirtingerDeriv e F x v := map_neg (wirtingerAddHom e F x) v
lemma wirtinger_sub_right (e v w) : wirtingerDeriv e F x (v - w) = wirtingerDeriv e F x v - wirtingerDeriv e F x w :=
  map_sub (wirtingerAddHom e F x) v w
lemma wirtinger_sum_right {ι} (e) (s : Finset ι) (v : ι → X) :
    wirtingerDeriv e F x (∑ i ∈ s, v i) = ∑ i ∈ s, wirtingerDeriv e F x (v i) := map_sum (wirtingerAddHom e F x) v s

lemma fderiv_eq_wirtinger_add (v : X) : fderiv ℝ F x v = wirtingerDeriv false F x v + wirtingerDeriv true F x v := by
  simp only [wirtingerDeriv, tw_false, tw_true, conj_I]; module

@[simp] lemma wirtingerDeriv_const (c : E) (e) (v : X) : wirtingerDeriv e (fun _ => c) x v = 0 := by simp [wirtingerDeriv]

lemma wirtinger_clm_comp (L : E →L[ℂ] E') (f : DifferentiableAt ℝ F x) (e v) :
    wirtingerDeriv e (fun y => L (F y)) x v = L (wirtingerDeriv e F x v) := by
  have : fderiv ℝ (fun y => L (F y)) x = _ := ((L.restrictScalars ℝ).hasFDerivAt.comp x f.hasFDerivAt).fderiv
  simp [wirtingerDeriv, this]

lemma wirtingerDeriv_sum {ι} {s : Finset ι} {F : ι → X → E} (f : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (e v) :
    wirtingerDeriv e (fun y => ∑ i ∈ s, F i y) x v = ∑ i ∈ s, wirtingerDeriv e (F i) x v := by
  simp [wirtingerDeriv, fderiv_fun_sum f, ← smul_sum]

lemma wirtinger_sub (f : DifferentiableAt ℝ F x) (g : DifferentiableAt ℝ G x) (e v) :
    wirtingerDeriv e (fun y => F y - G y) x v = wirtingerDeriv e F x v - wirtingerDeriv e G x v := by
  simp only [wirtingerDeriv, fderiv_fun_sub f g, sub_apply]; module

lemma wirtingerDeriv_smul {h : X → ℂ} (d : DifferentiableAt ℝ h x) (f : DifferentiableAt ℝ F x) (e v) :
    wirtingerDeriv e (fun y => h y • F y) x v = h x • wirtingerDeriv e F x v + wirtingerDeriv e h x v • F x := by
  simp only [wirtingerDeriv, fderiv_fun_smul d f, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  module

lemma wirtingerDeriv_mul {h k : X → ℂ} (d : DifferentiableAt ℝ h x) (f : DifferentiableAt ℝ k x) (e v) :
    wirtingerDeriv e (fun y => h y * k y) x v = h x * wirtingerDeriv e k x v + wirtingerDeriv e h x v * k x := wirtingerDeriv_smul d f e v

lemma wirtinger_tw (h : X → ℂ) (e e' v) :
    wirtingerDeriv e (fun y => tw e' (h y)) x v = tw e' (wirtingerDeriv (e != e') h x v) := by
  have k (v) : fderiv ℝ (fun y => conj (h y)) x v = conj (fderiv ℝ h x v) :=
    congr($(fderiv_star (𝕜 := ℝ) (f := h) (x := x)) v)
  cases e <;> cases e' <;> simp [wirtingerDeriv, k, map_ofNat, sub_eq_add_neg]

lemma fderiv_line {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {G : Y → E} {y w : Y} {v : X}
    (f : DifferentiableAt ℝ F x) (g : DifferentiableAt ℝ G y)
    (h : ∀ t : ℝ, F (x + t • v) = G (y + t • w)) : fderiv ℝ F x v = fderiv ℝ G y w := by
  rw [← f.lineDeriv_eq_fderiv, ← g.lineDeriv_eq_fderiv]; simp only [lineDeriv, h]

lemma wirtinger_eq_of_eq_on_line {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {G : Y → E} {y w : Y} {v : X}
    (f : DifferentiableAt ℝ F x) (g : DifferentiableAt ℝ G y)
    (h : ∀ t : ℂ, F (x + t • v) = G (y + t • w)) (e) : wirtingerDeriv e F x v = wirtingerDeriv e G y w := by
  rw [wirtingerDeriv, wirtingerDeriv, fderiv_line f g (v := v) (w := w) fun t => by simpa using h t,
    fderiv_line f g (v := I • v) (w := I • w) fun t => by simpa [mul_smul] using h (t * I)]

lemma wirtinger_linear (L : X →L[ℂ] E) (e v) : wirtingerDeriv e L x v = if e then 0 else L v := by
  have : fderiv ℝ L x = _ := (L.restrictScalars ℝ).fderiv
  cases e <;> simp [wirtingerDeriv, this, smul_smul]
  module

lemma wirtinger_of_affine_on_line {v : X} {u : E} (f : DifferentiableAt ℝ F x)
    (h : ∀ t : ℂ, F (x + t • v) = F x + t • u) (e) : wirtingerDeriv e F x v = if e then 0 else u := by
  let L : ℂ →L[ℂ] E := .toSpanSingleton ℂ u
  have d : DifferentiableAt ℝ L 0 := (L.restrictScalars ℝ).differentiableAt
  rw [wirtinger_eq_of_eq_on_line (G := fun t => F x + L t) (y := 0) (w := 1) f (d.const_add _) (by simpa [L] using h),
    wirtingerDeriv_add (differentiableAt_const _) d, wirtinger_linear]
  simp [L]

def wirtingerSecondDeriv (e e' : Bool) (F : X → E) (x v w : X) : E :=
  let B := fderiv ℝ (fderiv ℝ F) x
  (4⁻¹ : ℂ) • (B v w - tw e I • B (I • v) w - tw e' I • B v (I • w) + (tw e I * tw e' I) • B (I • v) (I • w))

lemma wirtingerSecondDeriv_symm (f : ContDiffAt ℝ ∞ F x) (e e' v w) : wirtingerSecondDeriv e e' F x v w = wirtingerSecondDeriv e' e F x w v := by
  have s := f.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  simp only [wirtingerSecondDeriv, s.eq w, s.eq (I • w)]; module

lemma wirtinger_wirtinger {Y : X → X} (f : ContDiffAt ℝ ∞ F x) (y : DifferentiableAt ℝ Y x) (e e' v) :
    wirtingerDeriv e (fun z => wirtingerDeriv e' F z (Y z)) x v =
      wirtingerSecondDeriv e e' F x v (Y x) + wirtingerDeriv e' F x (wirtingerDeriv (e != e') Y x v) := by
  have d : DifferentiableAt ℝ (fderiv ℝ F) x := (f.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have k : fderiv ℝ (fun z => wirtingerDeriv e' F z (Y z)) x = _ :=
    (((d.hasFDerivAt.clm_apply y.hasFDerivAt).sub
      ((d.hasFDerivAt.clm_apply (y.hasFDerivAt.const_smul I)).const_smul (tw e' I))).const_smul (2⁻¹ : ℂ)).fderiv
  rw [wirtingerDeriv, k]
  conv_rhs => rw [show wirtingerDeriv (e != e') Y x v = (2⁻¹ : ℂ) • (_ - _) from rfl, wirtinger_smul_right,
    wirtinger_sub_right, wirtinger_smul_right]
  cases e <;> cases e' <;> simp [wirtingerDeriv, wirtingerSecondDeriv, map_ofNat] <;> match_scalars <;> grind [I_sq]

end

variable {n : ℕ}

lemma cliff_mul_comm (A) (h : Coef n) : cliff A * mul h = mul h * cliff A :=
  FormOperator.ext fun W x _ => by simp

lemma wd_cliff (e) (X : SmoothVectorField n) (A) : wd e X * cliff A = cliff A * wd e X :=
  FormOperator.ext fun W x hx => by
    simp only [Module.End.mul_apply, wd_apply hx, cliff_apply]
    exact wirtinger_clm_comp A (W.smooth.diff hx) e _

lemma wd_mul (e) (X : SmoothVectorField n) (h : Coef n) : wd e X * mul h = mul h * wd e X + mul (h.der e X) :=
  FormOperator.ext fun W x hx => by
    simp only [Module.End.mul_apply, wd_apply hx, LinearMap.add_apply, Forms.add_apply, mul_apply]
    exact wirtingerDeriv_smul (h.smooth.diff hx) (W.smooth.diff hx) e _

def SmoothVectorField.der (Y : SmoothVectorField n) (e : Bool) (X : SmoothVectorField n) : SmoothVectorField n :=
  ⟨fun x => wirtingerDeriv e Y x (X x), Y.smooth.smooth_wirtingerDeriv X.smooth e⟩

lemma SmoothVectorField.der_apply (Y : SmoothVectorField n) (e X x) : Y.der e X x = wirtingerDeriv e Y x (X x) := rfl

lemma wd_wd (e e') (X Y : SmoothVectorField n) : wd e X * wd e' Y - wd e' Y * wd e X =
    wd e' (Y.der (e != e') X) - wd e (X.der (e' != e) Y) :=
  FormOperator.ext fun W x hx => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Forms.sub_apply, wd_apply hx]
    rw [wirtinger_congr_dom (fun _ h => wd_apply h e' Y W) hx, wirtinger_congr_dom (fun _ h => wd_apply h e X W) hx,
      wirtinger_wirtinger (W.smooth x hx) (Y.smooth.diff hx), wirtinger_wirtinger (W.smooth x hx) (X.smooth.diff hx),
      wirtingerSecondDeriv_symm (W.smooth x hx), add_sub_add_left_eq_sub]
    rfl

lemma wd_eq_sum {ι} [Fintype ι] (e) {X : SmoothVectorField n} (h : ι → Coef n) (Y : ι → SmoothVectorField n)
    (k : ∀ x ∈ dom n, X x = ∑ i, h i x • Y i x) : wd e X = ∑ i, mul ((h i).bar e) * wd e (Y i) :=
  FormOperator.ext fun W x hx => by simp [wd_apply hx, k x hx, wirtinger_sum_right, wirtinger_smul_right]

lemma wd_congr (e) {X Y : SmoothVectorField n} (k : ∀ x ∈ dom n, X x = Y x) : wd e X = wd e Y :=
  FormOperator.ext fun W x hx => by simp [wd_apply hx, k x hx]

lemma wd_eq_zero (e) {X : SmoothVectorField n} (k : ∀ x ∈ dom n, X x = 0) : wd e X = 0 :=
  FormOperator.ext fun W x hx => by simp [wd_apply hx, k x hx]

end FormsAsCovers.Infinity.Newton
