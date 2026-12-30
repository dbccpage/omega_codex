import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.Statement
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
set_option autoImplicit false
open scoped ContDiff
open Filter
noncomputable section
namespace ArtinGaloisProofs.WhitneyFormSplit

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def WedgeOfDifferentials (φ : ι → E → ℝ) : ∀ m : ℕ, (Fin m → ι) → E → E [⋀^Fin m]→L[ℝ] ℝ
  | 0, _, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | m + 1, t, x => extDeriv (fun y => φ (t 0) y • WedgeOfDifferentials φ m (Fin.tail t) y) x

def ElementaryWhitneyForm (φ : ι → E → ℝ) (n : ℕ) (t : Fin (n + 1) → ι) (x : E) : E [⋀^Fin n]→L[ℝ] ℝ :=
  φ (t 0) x • WedgeOfDifferentials φ n (Fin.tail t) x

theorem Ps_succ (φ : ι → E → ℝ) (m : ℕ) (t : Fin (m + 1) → ι) : WedgeOfDifferentials φ (m + 1) t = extDeriv (ElementaryWhitneyForm φ m t) := rfl

theorem extDeriv_zero' {m : ℕ} (y : E) : extDeriv (fun _ : E => (0 : E [⋀^Fin m]→L[ℝ] ℝ)) y = 0 := by
  ext v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

theorem extDeriv_ev {m : ℕ} {f : E → E [⋀^Fin m]→L[ℝ] ℝ} {x : E} (h : f =ᶠ[nhds x] fun _ => 0) :
    extDeriv f =ᶠ[nhds x] fun _ => 0 := by
  filter_upwards [h.eventually_nhds] with y hy
  rw [(show f =ᶠ[nhds y] fun _ => 0 from hy).extDeriv_eq, extDeriv_zero']

variable {φ : ι → E → ℝ}

theorem Ps_ev : ∀ (m : ℕ) (t : Fin m → ι) (x : E), (∃ i, φ (t i) =ᶠ[nhds x] fun _ => 0) →
    WedgeOfDifferentials φ m t =ᶠ[nhds x] fun _ => 0
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | m + 1, t, x, ⟨i, hi⟩ => by
    rw [Ps_succ]
    refine extDeriv_ev ?_
    induction i using Fin.cases with
    | zero => filter_upwards [hi] with y hy; simp [ElementaryWhitneyForm, hy]
    | succ j =>
      filter_upwards [Ps_ev m (Fin.tail t) x ⟨j, hi⟩] with y hy
      simp [ElementaryWhitneyForm, hy]

theorem Wd_ev (n : ℕ) (t : Fin (n + 1) → ι) (x : E) (h : ∃ i, φ (t i) =ᶠ[nhds x] fun _ => 0) :
    ElementaryWhitneyForm φ n t =ᶠ[nhds x] fun _ => 0 := by
  obtain ⟨i, hi⟩ := h
  induction i using Fin.cases with
  | zero => filter_upwards [hi] with y hy; simp [ElementaryWhitneyForm, hy]
  | succ j =>
    filter_upwards [Ps_ev n (Fin.tail t) x ⟨j, hi⟩] with y hy
    simp [ElementaryWhitneyForm, hy]

variable {s : Set E} (hs : IsOpen s) (hφ : ∀ g, ContDiffOn ℝ ∞ (φ g) s)
include hs hφ

theorem Ps_smooth : ∀ (m : ℕ) (t : Fin m → ι), ContDiffOn ℝ ∞ (WedgeOfDifferentials φ m t) s
  | 0, _ => contDiffOn_const
  | m + 1, t => by
    have hw : ContDiffOn ℝ ∞ (ElementaryWhitneyForm φ m t) s := (hφ (t 0)).smul (Ps_smooth m (Fin.tail t))
    have hf := hw.fderiv_of_isOpen hs (m := ∞) (by simp)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp_contDiffOn hf

theorem Wd_smooth (n : ℕ) (t : Fin (n + 1) → ι) : ContDiffOn ℝ ∞ (ElementaryWhitneyForm φ n t) s :=
  (hφ (t 0)).smul (Ps_smooth hs hφ n (Fin.tail t))

theorem Ps_closed : ∀ (m : ℕ) (t : Fin m → ι), ∀ x ∈ s, extDeriv (WedgeOfDifferentials φ m t) x = 0
  | 0, t, x, _ => by
    have : WedgeOfDifferentials φ 0 t = fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := rfl
    rw [this]
    ext v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | m + 1, t, x, hx => by
    rw [Ps_succ]
    exact extDeriv_extDeriv_apply ((Wd_smooth hs hφ m t).contDiffAt (hs.mem_nhds hx))
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)

theorem Ps_wedge (m : ℕ) (t : Fin (m + 1) → ι) {x : E} (hx : x ∈ s) (v : Fin (m + 1) → E) :
    WedgeOfDifferentials φ (m + 1) t x v = ∑ j : Fin (m + 1),
      (-1 : ℝ) ^ j.val * (fderiv ℝ (φ (t 0)) x (v j) * WedgeOfDifferentials φ m (Fin.tail t) x (j.removeNth v)) := by
  have hd0 : DifferentiableAt ℝ (φ (t 0)) x :=
    ((hφ (t 0)).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (WedgeOfDifferentials φ m (Fin.tail t)) x :=
    ((Ps_smooth hs hφ m (Fin.tail t)).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  have hdw : DifferentiableAt ℝ (ElementaryWhitneyForm φ m t) x := hd0.smul hd1
  have hc := Ps_closed hs hφ m (Fin.tail t) x hx
  have hc' : ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val • fderiv ℝ (fun y => WedgeOfDifferentials φ m (Fin.tail t) y (j.removeNth v)) x (v j) = 0 := by
    rw [← extDeriv_apply hd1 v, hc]; rfl
  rw [Ps_succ, extDeriv_apply hdw v]
  have e : ∀ j : Fin (m + 1), fderiv ℝ (fun y => ElementaryWhitneyForm φ m t y (j.removeNth v)) x (v j) =
      φ (t 0) x * fderiv ℝ (fun y => WedgeOfDifferentials φ m (Fin.tail t) y (j.removeNth v)) x (v j) +
        WedgeOfDifferentials φ m (Fin.tail t) x (j.removeNth v) * fderiv ℝ (φ (t 0)) x (v j) := by
    intro j
    have : (fun y => ElementaryWhitneyForm φ m t y (j.removeNth v)) = fun y => φ (t 0) y * WedgeOfDifferentials φ m (Fin.tail t) y (j.removeNth v) := by
      funext y; simp [ElementaryWhitneyForm]
    rw [this, ((hd0.hasFDerivAt).fun_mul ((hd1.continuousAlternatingMap_apply_const (j.removeNth v)).hasFDerivAt)).fderiv]
    simp [fderiv_continuousAlternatingMap_apply_const_apply hd1]
  simp only [e, smul_add, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val • (φ (t 0) x * fderiv ℝ (fun y => WedgeOfDifferentials φ m (Fin.tail t) y (j.removeNth v)) x (v j)) = 0 := by
    simp only [← mul_smul_comm]
    rw [← Finset.mul_sum, hc', mul_zero]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul]
  push_cast
  ring

end ArtinGaloisProofs.WhitneyFormSplit
