import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.ExteriorAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
namespace Arakelov.Hodge
open Module ComplexConjugate Ext Filter Topology
open scoped ContDiff
variable {E E' E'' : Type} [Plane E] [Plane E'] [Plane E''] {x : E} {f g : E → ℂ} {α β : E → Ext E}

variable (E) in
def coord (i : Fin (finrank ℝ E)) : E →L[ℝ] ℂ := Complex.ofRealCLM.comp ((finBasis ℝ E).coord i).toContinuousLinearMap

theorem sum_coord (w : E →L[ℝ] ℂ) : ∑ i, w (finBasis ℝ E i) • ι (coord E i) = ι w := by
  simp only [← map_smul, ← map_sum]; congr 1; ext v
  simpa [coord, mul_comm, -Basis.sum_repr] using congr(w $((finBasis ℝ E).sum_repr v))

def d (α : E → Ext E) (x : E) : Ext E := ∑ i, ι (coord E i) * fderiv ℝ α x (finBasis ℝ E i)

def fn : (E → ℂ) →ₐ[ℂ] E → Ext E := (Algebra.ofId ℂ _).compLeft E

theorem fn_apply : fn f x = f x • 1 := Algebra.algebraMap_eq_smul_one (A := Ext E) (f x)

def pull (F : E' → E) : (E → Ext E) →ₐ[ℂ] E' → Ext E' := AlgHom.pi fun x => (Ext.map (fderiv ℝ F x)).comp (Pi.evalAlgHom ℂ _ (F x))

theorem pull_apply (F : E' → E) (x) : pull F α x = Ext.map (fderiv ℝ F x) (α (F x)) := rfl

theorem smooth_linear {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Module.Finite ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (L : V →ₗ[ℂ] W)
    {f : E → V} (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun x => L (f x)) x := (L.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffAt x h

theorem _root_.ContDiffAt.diff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} (h : ContDiffAt ℝ ∞ f x) : DifferentiableAt ℝ f x := h.differentiableAt (by simp)

theorem _root_.ContDiffAt.near {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} (h : ContDiffAt ℝ ∞ f x) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((h.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)

theorem _root_.ContDiffAt.along {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {v : E → E} (h : ContDiffAt ℝ ∞ f x) (k : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun x => fderiv ℝ f x (v x)) x := (h.fderiv_right le_rfl).clm_apply k

theorem smooth_ι {w : E → E →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ w x) : ContDiffAt ℝ ∞ (fun x => ι (w x)) x :=
  ((ι (E := E)).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffAt x h

theorem smooth_fn (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fn f) x := smooth_linear (Algebra.linearMap ℂ (Ext E)) h

theorem d_congr (h : α =ᶠ[𝓝 x] β) : d α x = d β x := by simp only [d, h.fderiv_eq]

@[simp] theorem d_const (a : Ext E) : d (fun _ => a) x = 0 := by simp [d]

theorem d_add (a : DifferentiableAt ℝ α x) (b : DifferentiableAt ℝ β x) : d (α + β) x = d α x + d β x := by simp [d, fderiv_add a b, mul_add, Finset.sum_add_distrib]

theorem d_smul (c : ℂ) : d (c • α) = c • d α := by ext; simp [d, fderiv_const_smul_field, Finset.smul_sum]

theorem d_mul (a : DifferentiableAt ℝ α x) (b : DifferentiableAt ℝ β x) : d (α * β) x = d α x * β x + scale (-1) (α x) * d β x := by
  simp [d, fderiv_mul' a b, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, ← ι_mul, add_comm]

theorem d_fn (h : DifferentiableAt ℝ f x) : d (fn f) x = ι (fderiv ℝ f x) := by
  simp [d, show fn f = fun x => f x • 1 from funext fun _ => fn_apply, fderiv_smul_const h, sum_coord]

theorem fderiv_linear (L : Ext E →ₗ[ℝ] Ext E) (h : DifferentiableAt ℝ α x) (v) : fderiv ℝ (fun x => L (α x)) x v = L (fderiv ℝ α x v) :=
  congr($((L.toContinuousLinearMap.hasFDerivAt.comp x h.hasFDerivAt).fderiv) v)

theorem scale_d (h : DifferentiableAt ℝ α x) (t : ℝ) : scale t (d α x) = (t : ℂ) • d (fun x => scale t (α x)) x := by
  simp [d, scale_ι, show ∀ v, fderiv ℝ (fun x => scale t (α x)) x v = _ from fderiv_linear ((scale t).toLinearMap.restrictScalars ℝ) h, Finset.smul_sum]

def barReal : Ext E →ₗ[ℝ] Ext E := ⟨bar.toAddHom, fun t a => (bar.map_smulₛₗ (t : ℂ) a).trans (by simp)⟩

theorem d_bar (h : DifferentiableAt ℝ α x) : d (fun x => bar (α x)) x = bar (d α x) := by
  simp only [d, map_sum, bar_mul, bar_ι]
  exact Finset.sum_congr rfl fun i _ => congrArg₂ (ι · * ·) (by ext; simp [coord]) (fderiv_linear barReal h _)

theorem d_ι {w : E → E →L[ℝ] ℂ} (h : DifferentiableAt ℝ w x) : d (fun x => ι (w x)) x = ∑ i, ι (coord E i) * ι (fderiv ℝ w x (finBasis ℝ E i)) :=
  Finset.sum_congr rfl fun _ _ => congrArg _ (DFunLike.congr_fun (((ι (E := E)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp x h.hasFDerivAt).fderiv _)

theorem d_d (h : ContDiffAt ℝ ∞ f x) : d (fun x => ι (fderiv ℝ f x)) x = 0 := by
  refine (smul_eq_zero.1 ((two_smul ℂ _).trans (add_eq_zero_iff_eq_neg.2 ?_))).resolve_left two_ne_zero
  simp only [d_ι (h.fderiv_right le_rfl).diff, ← sum_coord (fderiv ℝ (fderiv ℝ f) x _), Finset.mul_sum, mul_smul_comm, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]; congr! 2
  rw [ι_swap, smul_neg, h.isSymmSndFDerivAt (by simp)]

theorem pull_const {F : E → E'} (h : ContDiffAt ℝ ∞ F x) (a) : ContDiffAt ℝ ∞ (pull F fun _ => a) x ∧ d (pull F fun _ => a) x = 0 := by
  change ContDiffAt ℝ ∞ (fun x => Ext.map (fderiv ℝ F x) a) x ∧ d (fun x => Ext.map (fderiv ℝ F x) a) x = 0
  induction a with
  | one => simp [contDiffAt_const]
  | add _ _ a b => simp only [map_add]; exact ⟨a.1.add b.1, (d_add a.1.diff b.1.diff).trans (by rw [a.2, b.2, add_zero])⟩
  | ι_mul w _ a =>
    have s := smooth_ι ((contDiffAt_const (c := w)).clm_comp (h.fderiv_right le_rfl))
    have z : d (fun x => ι (w.comp (fderiv ℝ F x))) x = 0 :=
      (d_congr (h.near.mono fun y k => congrArg ι (w.hasFDerivAt.comp y k.hasFDerivAt).fderiv.symm)).trans (d_d (w.contDiff.comp_contDiffAt x h))
    simp only [map_mul, map_ι]
    exact ⟨s.mul a.1, (d_mul s.diff a.1.diff).trans (by simp [z, a.2])⟩

theorem d_sum {κ : Type} [Fintype κ] {α : κ → E → Ext E} (h : ∀ k, DifferentiableAt ℝ (α k) x) : d (∑ k, α k) x = ∑ k, d (α k) x := by
  simp only [d, fderiv_sum fun k _ => h k, sum_apply, Finset.mul_sum]; exact Finset.sum_comm

@[simp] theorem pull_fn (F : E' → E) : pull F (fn f) = fn (f ∘ F) := funext fun _ => AlgHom.commutes (Ext.map _) _

theorem d_pull {F : E' → E} {x} (h : ContDiffAt ℝ ∞ F x) (a : ContDiffAt ℝ ∞ α (F x)) : d (pull F α) x = pull F (d α) x := by
  let b := finBasis ℂ (Ext E)
  have s (k) := smooth_linear (b.coord k) a
  have t (k) := (s k).comp x h
  rw [show α = ∑ k, fn (fun x => b.coord k (α x)) * fun _ => b k by ext; simp [fn_apply], map_sum, pull_apply,
    d_sum fun k => (smooth_fn (s k)).diff.mul (differentiableAt_const _)]
  simp only [map_mul, pull_fn]
  rw [d_sum fun k => (smooth_fn (t k)).diff.mul (pull_const h _).1.diff, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d_mul (smooth_fn (t k)).diff (pull_const h _).1.diff, d_mul (smooth_fn (s k)).diff (differentiableAt_const _), (pull_const h _).2, d_fn (t k).diff, d_fn (s k).diff,
    fderiv_comp x (s k).diff h.diff]
  simp [pull_apply]

theorem pull_pull {F : E' → E} {G : E'' → E'} (a : Differentiable ℝ F) (b : Differentiable ℝ G) : pull G (pull F α) = pull (F ∘ G) α := by
  ext x; simp [pull_apply, fderiv_comp x (a _) (b _)]

def part (u : ℂ) : (E →L[ℝ] ℂ) →ₗ[ℂ] E →L[ℝ] ℂ := .id + u • ⟨⟨(·.comp (Complex.I • .id ℝ E)), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem part_apply (u w) (v : E) : part u w v = w v + u * w (Complex.I • v) := rfl

def del (u : ℂ) (f : E → ℂ) (x : E) : Ext E := ι (part u (fderiv ℝ f x))

theorem smooth_del (u) (h : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (del u f) x :=
  smooth_ι (((part (E := E) u).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffAt x (h.fderiv_right le_rfl))

end Arakelov.Hodge
