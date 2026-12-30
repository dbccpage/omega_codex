import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.Defs
import Mathlib.Analysis.Analytic.Polynomial

noncomputable section
namespace Arakelov.Hodge
open ComplexConjugate Filter Topology GaussianVarieties
open Ext (ι pair)
open MvPolynomial (eval aeval)
open scoped ContDiff
variable {S T U : Blocks} {e e' : ℂ → ℂ} {F : AmbientAffineSpace T → AmbientAffineSpace S} {G : AmbientAffineSpace U → AmbientAffineSpace T} {α : Ambient S} {a b : Form S} {m n : ℤ} {p q : ℕ}

namespace Form

@[simp] theorem scale_scale (z z') : scale z (scale z' a) = scale (z' * z) a := by induction a; simp [scale_res]
@[simp] theorem scale_one : scale 1 a = a := by induction a; simp [scale_res]
@[simp] theorem scale_fn (z) (f : AmbientAffineSpace S → ℂ) : scale z (res (fn f)) = res (fn f) := congrArg res (funext fun _ => AlgHom.commutes (Ext.map _) _)
@[simp] theorem bar_one : bar (1 : Form S) = 1 := by rw [← map_one res, bar_res]; simp; rfl
@[simp] theorem bar_mul : bar (a * b) = bar a * bar b := by induction a; induction b; simp only [← map_mul res, bar_res]; simp [Pi.mul_def]
@[simp] theorem bar_bar : bar (bar a) = a := by induction a; simp [bar_res]
@[simp] theorem scale_bar (z) : scale z (bar a) = bar (scale z a) := by induction a; simp [bar_res, scale_res, Ext.scale]

end Form
open Form

theorem Ext.swap {E : Type} [Plane E] (a b : Ext E) : a * b + a * b + scale (-1) b * scale (-1) a = b * a + scale (-1) b * a + b * scale (-1) a := by
  induction a generalizing b with
  | one => simp; abel
  | add _ _ h k => simp only [map_add, add_mul, mul_add]; linear_combination (norm := abel) h b + k b
  | ι_mul w a ih =>
    have := congr(ι w * $(ih b))
    simp only [mul_add, ← mul_assoc, ι_mul w b, ι_mul w (scale _ b), Ext.scale_scale, neg_mul_neg, mul_one, Ext.scale_one] at this
    simp only [map_mul, par_ι, neg_mul, mul_neg, ← mul_assoc]
    linear_combination (norm := abel) this

theorem charge_comm (h : a ∈ charge S m) (k : b ∈ charge S n) : a * b = (-1 : ℂ) ^ (m * n) • (b * a) := by
  have : a * b + a * b + scale (-1) b * scale (-1) a = b * a + scale (-1) b * a + b * scale (-1) a := by
    induction a; induction b; simp only [scale_res, ← map_mul res, ← map_add res]; exact congrArg res (funext fun _ => Ext.swap ..)
  rw [mem_charge.1 h _ (by simp), mem_charge.1 k _ (by simp)] at this
  by_cases i : Even m <;> by_cases j : Even n <;> simp [neg_one_zpow_eq_ite, Int.even_mul, i, j, -Int.not_even_iff_odd] at this ⊢ <;>
    linear_combination (norm := module) (2⁻¹ : ℂ) • this

theorem charge_mul (h : a ∈ charge S m) (k : b ∈ charge S n) : a * b ∈ charge S (m + n) := mem_charge.2 fun z e => by
  rw [map_mul, mem_charge.1 h z e, mem_charge.1 k z e, smul_mul_smul_comm, zpow_add₀ (by rintro rfl; simp at e)]

theorem type_le_charge : type S p q ≤ charge S (p - q) := fun a h => mem_charge.2 fun z e => by
  rw [mem_type.1 h, zpow_sub₀ (by rintro rfl; simp at e), ← Complex.inv_eq_conj e]; simp [div_eq_mul_inv]

theorem type_mul {p' q'} (h : a ∈ type S p q) (k : b ∈ type S p' q') : a * b ∈ type S (p + p') (q + q') := mem_type.2 fun z => by
  rw [map_mul, mem_type.1 h, mem_type.1 k, smul_mul_smul_comm]; congr 1; ring

theorem bar_charge (h : a ∈ charge S m) : bar a ∈ charge S (-m) := mem_charge.2 fun z e => by simp [mem_charge.1 h z e, ← Complex.inv_eq_conj e]

theorem bar_type (h : a ∈ type S p q) : bar a ∈ type S q p := mem_type.2 fun z => by simp [mem_type.1 h, mul_comm]

theorem Basic.d_bar (h : Basic α) : res (d fun x => Ext.bar (α x)) = Form.bar (res (d α)) := (res_congr fun _ m => Hodge.d_bar (h.smooth m).diff).trans bar_res.symm

theorem bar_closed : a ∈ closed S → bar a ∈ closed S := fun ⟨_, h, e⟩ => ⟨_, ⟨h.1.bar, by rw [h.1.d_bar, h.2, map_zero]⟩, e ▸ bar_res.symm⟩

namespace IsMap
variable (h : IsMap e F)
include h

theorem diff : Differentiable ℝ F := h.smooth.differentiable (by simp)

theorem comp (k : IsMap e' G) : IsMap (e ∘ e') (F ∘ G) where
  smooth := h.smooth.comp k.smooth
  linear x z v := by simp [fderiv_comp x (h.diff _) (k.diff _), h.linear, k.linear]
  homogeneous n := let ⟨_, n, e⟩ := k.homogeneous n; by simpa [e] using (h.homogeneous n).imp fun _ => .imp_right fun h x => h (G x)
  maps x m := ⟨(h.maps _ (k.maps x m).1).1, fderiv_comp x (h.diff _) (k.diff _) ▸ (h.maps _ (k.maps x m).1).2.comp (k.maps x m).2⟩

theorem pull_pull (k : IsMap e' G) : k.pull (h.pull a) = (h.comp k).pull a := by induction a; simp only [pull_res, Hodge.pull_pull h.diff k.diff]

theorem smooth_comp {f} (k : Smooth f) : Smooth (f ∘ F) :=
  ⟨fun x m => ((h.smooth.continuous.tendsto x).eventually (k.1 _ (h.maps x m).1)).mono fun y s => s.comp y h.smooth.contDiffAt,
    fun n x => (h.homogeneous n).elim fun _ e => (congrArg f (e.2 x)).trans (k.2 e.1 _)⟩

theorem exists_basic (k : Basic α) : ∃ β, Basic β ∧ res β = h.pull (res α) ∧ res (d β) = h.pull (res (d α)) := by
  suffices ∃ β, Basic β ∧ ∀ x ∈ locus T, β =ᶠ[𝓝 x] Hodge.pull F α from this.imp fun _ => .imp_right fun e => ⟨res_congr fun x m => (e x m).eq_of_nhds,
    res_congr fun x m => (d_congr (e x m)).trans (d_pull h.smooth.contDiffAt (k.smooth (h.maps x m).1))⟩
  induction k with
  | fn k => exact ⟨_, .fn (h.smooth_comp k), by simp⟩
  | df k => exact ⟨_, .df (h.smooth_comp k), fun x m => ((h.smooth.continuous.tendsto x).eventually (k.1 _ (h.maps x m).1)).mono fun y s => by
      simp [pull_apply, fderiv_comp y s.diff (h.diff y)]⟩
  | add _ _ a b => exact let ⟨_, a, e⟩ := a; let ⟨_, b, f⟩ := b; ⟨_, a.add b, fun x m => by simpa using (e x m).add (f x m)⟩
  | mul _ _ a b => exact let ⟨_, a, e⟩ := a; let ⟨_, b, f⟩ := b; ⟨_, a.mul b, fun x m => by simpa using (e x m).mul (f x m)⟩

theorem pull_basic : a ∈ basic S → h.pull a ∈ basic T := fun ⟨_, k, e⟩ => (h.exists_basic k).imp fun _ b => ⟨b.1, e ▸ b.2.1⟩
theorem pull_closed : a ∈ closed S → h.pull a ∈ closed T := fun ⟨_, k, e⟩ => (h.exists_basic k.1).imp fun _ b => ⟨⟨b.1, by rw [b.2.2, k.2, map_zero]⟩, e ▸ b.2.1⟩
theorem pull_exact : a ∈ exact S → h.pull a ∈ exact T := fun ⟨_, k, e⟩ => (h.exists_basic k).imp fun _ b => ⟨b.1, e ▸ b.2.2⟩

@[simp] theorem scale_pull (z) : scale z (h.pull a) = h.pull (scale (e z) a) := by
  induction a; exact congrArg res (funext fun x => (Ext.map_scale _ _ (h.linear x z)).symm)

@[simp] theorem bar_pull : bar (h.pull a) = h.pull (bar a) := by induction a; simp only [pull_res, bar_res]; congr; ext; simp [pull_apply]

omit h
theorem pull_charge (h : IsMap id F) (k : a ∈ charge S m) : h.pull a ∈ charge T m := by simp_all [mem_charge]
theorem pull_type (h : IsMap id F) (k : a ∈ type S p q) : h.pull a ∈ type T p q := by simp_all [mem_type]

theorem pull_id (h : IsMap e (id : AmbientAffineSpace S → _)) : h.pull a = a := by induction a; rw [pull_res]; congr; ext; simp [pull_apply]

end IsMap

theorem exact_mul : a ∈ exact S → b ∈ closed S → a * b ∈ exact S := by
  rintro ⟨α, h, rfl⟩ ⟨β, k, rfl⟩; exact ⟨_, h.mul k.1, by simp [h.d_mul k.1, k.2]⟩

theorem contDiff_eval {σ : Type} [Fintype σ] (f : MvPolynomial σ ℂ) : ContDiff ℂ ∞ (eval · f) := (AnalyticOnNhd.eval_mvPolynomial f).contDiff

theorem eval_torus {g} {f : S.Poly ℂ} (h : f ∈ S.forms ℂ g) (t x) : eval (torus t x) f = (∏ i, t i ^ g i) * eval x f := by
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m e => ?_
  rw [mul_left_comm, ← h (MvPolynomial.mem_support_iff.1 e)]
  have e (i) : Finsupp.weight (fun s : S.Var => (Pi.single s.1 1 : S.ι → ℤ)) m i = (∑ j, m ⟨i, j⟩ : ℕ) := by
    rw [Finsupp.weight_eq_sum, Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun _ n => by simp [n.symm]]; simp
  simp only [torus_apply, e, zpow_natCast, mul_pow, Finset.prod_mul_distrib, Fintype.prod_sigma, Finset.prod_pow_eq_pow_sum]

theorem isMap_eval {p : S.Var → T.Poly ℂ} (g : S.ι → T.ι → ℤ) (mem : ∀ s, p s ∈ T.forms ℂ (g s.1)) (le : S.ideal ℂ ≤ (T.ideal ℂ).comap (aeval p))
    (n : ∀ x ∈ locus T, (eval x <| p ·) ∈ opens S) : IsMap id fun x s => eval x (p s) := by
  have c := contDiff_pi.2 fun s => contDiff_eval (p s)
  have d := c.differentiable (by simp)
  have e (f x) : eval (eval x <| p ·) f = eval x (aeval p f) := (MvPolynomial.comp_aeval_apply _ (aeval x) f).symm
  refine ⟨c.restrict_scalars ℝ, fun x => by simp [(d x).fderiv_restrictScalars ℝ], fun {t} n => ⟨fun i => ∏ j, t j ^ g i j,
    fun i => Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (n j), fun x => funext fun s => eval_torus (mem s) ..⟩,
    fun x m => ⟨⟨n x m, fun f k => (e ..).trans (m.2 _ (le k))⟩, fun v h f k => ?_⟩⟩
  rw [← h _ (le k), (d x).fderiv_restrictScalars ℝ]
  simp only [← e]
  exact (DFunLike.congr_fun (fderiv_comp x ((contDiff_eval f).differentiable (by simp) _) (d x)) v).symm

theorem isMap_rename (f : S.Var → T.Var) (g : S.ι → T.ι) (b : ∀ s, (f s).1 = g s.1) (le : (S.ideal ℂ).map (MvPolynomial.rename (R := ℂ) f) ≤ T.ideal ℂ)
    (n : ∀ x ∈ opens T, x ∘ f ∈ opens S) : IsMap id (· ∘ f : AmbientAffineSpace T → AmbientAffineSpace S) := by
  simpa using! isMap_eval (p := fun s => .X (f s)) (fun i => Pi.single (g i) 1) (fun s => b s ▸ MvPolynomial.isWeightedHomogeneous_X ..)
    (by simpa [MvPolynomial.rename_eq_aeval] using! Ideal.map_le_iff_le_comap.1 le) fun x m => by simpa using! n x m.1

variable (S T)

theorem isMap_fst : IsMap id (· ∘ S.inl T : AmbientAffineSpace (S.prod T) → AmbientAffineSpace S) :=
  isMap_rename _ .inl (fun _ => rfl) (le_sup_left.trans (S.ideal_prod T ℂ).ge) fun _ h i => h (.inl i)

theorem isMap_snd : IsMap id (· ∘ S.inr T : AmbientAffineSpace (S.prod T) → AmbientAffineSpace T) :=
  isMap_rename _ .inr (fun _ => rfl) (le_sup_right.trans (S.ideal_prod T ℂ).ge) fun _ h i => h (.inr i)

variable {S T}

def box (a : Form S) (b : Form T) : Form (S.prod T) := (isMap_fst S T).pull a * (isMap_snd S T).pull b

theorem fderiv_eval {σ A : Type} [Fintype σ] [CommRing A] [Algebra A ℂ] (f : MvPolynomial σ A) (x) :
    HasFDerivAt (𝕜 := ℂ) (E := σ → ℂ) (aeval · f) (∑ j, aeval x (f.pderiv j) • .proj j) x := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C]; exact (hasFDerivAt_const _ x).congr_fderiv (by ext; simp)
  | add _ _ a b => simp only [map_add]; exact (a.add b).congr_fderiv (by ext; simp [add_mul, Finset.sum_add_distrib])
  | mul_X f j a =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact (a.mul (hasFDerivAt_apply j x)).congr_fderiv (by ext; simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite (aeval x), Finset.mul_sum, mul_assoc])

theorem mem_tangent {x v : AmbientAffineSpace S} : x ∈ locus S ∧ v ∈ tangent S x ↔
    x ∈ opens S ∧ ∀ i, ∀ f ∈ (S.factor i).eqs, aeval (x ⟨i, ·⟩) f = 0 ∧ ∑ j, aeval (x ⟨i, ·⟩) (f.pderiv j) * v ⟨i, j⟩ = 0 := by
  have d (f : S.Poly ℂ) := (contDiff_eval f).differentiable (by simp) x
  let I : Ideal (S.Poly ℂ) :=
    { carrier := {f | eval x f = 0 ∧ fderiv ℂ (eval · f) x v = 0}
      zero_mem' := by simp
      add_mem' := by simp +contextual [fderiv_fun_add (d _) (d _)]
      smul_mem' := by simp +contextual [fderiv_fun_mul (d _) (d _)] }
  refine and_assoc.trans (and_congr_right' (forall₂_and.symm.trans ((Ideal.span_le (I := I)).trans ?_)))
  simp only [Set.iUnion_subset_iff, Set.image_subset_iff]
  refine forall₃_congr fun i f _ => ?_
  have e (x : AmbientAffineSpace S) : eval x (aeval (fun j => (.X ⟨i, j⟩ : S.Poly ℂ)) f) = aeval (x ⟨i, ·⟩) f := by clear * -; induction f using MvPolynomial.induction_on <;> simp_all
  have : HasFDerivAt (fun x : AmbientAffineSpace S => aeval (x ⟨i, ·⟩) f) _ x := (fderiv_eval f _).comp x (ContinuousLinearMap.pi fun j => .proj (R := ℂ) (φ := fun _ => ℂ) (⟨i, j⟩ : S.Var)).hasFDerivAt
  change _ = _ ∧ _ = _ ↔ _
  simp only [e, this.fderiv]; simp

variable (S) in
theorem isMap_star : IsMap conj (star : AmbientAffineSpace S → AmbientAffineSpace S) := by
  have d (x v : AmbientAffineSpace S) : fderiv ℝ star x v = star v := DFunLike.congr_fun (starL' ℝ).fderiv v
  have e {σ : Type} (x : σ → ℂ) (f : MvPolynomial σ ℤ) : aeval (fun j => conj (x j)) f = conj (aeval x f) := (MvPolynomial.comp_aeval_apply x (starRingEnd ℂ).toIntAlgHom f).symm
  have key {x v} (h : x ∈ locus S ∧ v ∈ tangent S x) : star x ∈ locus S ∧ star v ∈ tangent S (star x) := by
    rw [mem_tangent] at h ⊢
    simpa only [opens, Set.mem_ofPred, Pi.star_apply, RCLike.star_def, e, ← map_mul, ← map_sum, ne_eq, map_eq_zero] using h
  exact ⟨(starL' ℝ).contDiff, by simp [d], fun {t} n => ⟨star t, by simpa, fun _ => by ext; simp⟩,
    fun x m => ⟨(key (v := 0) ⟨m, by simp [tangent]⟩).1, fun v h => (d x v).symm ▸ (key ⟨m, h⟩).2⟩⟩

def flip : Form S →ₐ[ℂ] Form S := (isMap_star S).pull

end Arakelov.Hodge
