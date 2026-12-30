import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Hodge
open Matrix Filter Topology
open scoped ContDiff Kronecker

structure HasDirDeriv (f : ℂ → ℝ) (a : ℝ) (w v : ℂ) : Prop where
  smooth : ContDiffAt ℝ ∞ f w
  eq : fderiv ℝ f w v = a

variable {w v : ℂ}

namespace HasDirDeriv
variable {f g : ℂ → ℝ} {a b : ℝ}

theorem hasFDerivAt (h : HasDirDeriv f a w v) : HasFDerivAt f (fderiv ℝ f w) w :=
  (h.smooth.differentiableAt (by simp)).hasFDerivAt

theorem congr_deriv (h : HasDirDeriv f a w v) (e : a = b) : HasDirDeriv f b w v := e ▸ h

theorem congr (h : HasDirDeriv f a w v) (e : g =ᶠ[𝓝 w] f) : HasDirDeriv g a w v :=
  ⟨h.smooth.congr_of_eventuallyEq e, by rw [e.fderiv_eq, h.eq]⟩

theorem const (c : ℝ) : HasDirDeriv (fun _ => c) 0 w v := ⟨contDiffAt_const, by simp⟩

theorem neg (h : HasDirDeriv f a w v) : HasDirDeriv (fun y => -f y) (-a) w v :=
  ⟨h.smooth.neg, by simp [h.eq]⟩

theorem add (h : HasDirDeriv f a w v) (k : HasDirDeriv g b w v) :
    HasDirDeriv (fun y => f y + g y) (a + b) w v :=
  ⟨h.smooth.add k.smooth, by simp [(h.hasFDerivAt.fun_add k.hasFDerivAt).fderiv, h.eq, k.eq]⟩

theorem mul (h : HasDirDeriv f a w v) (k : HasDirDeriv g b w v) :
    HasDirDeriv (fun y => f y * g y) (a * g w + f w * b) w v :=
  ⟨h.smooth.mul k.smooth, by
    simp [(h.hasFDerivAt.fun_mul k.hasFDerivAt).fderiv, h.eq, k.eq, add_comm, mul_comm a]⟩

theorem comp {φ : ℝ → ℝ} (h : HasDirDeriv f a w v) (smooth : ContDiffAt ℝ ∞ φ (f w))
    (hφ : HasDerivAt φ b (f w)) : HasDirDeriv (φ ∘ f) (b * a) w v :=
  ⟨smooth.comp w h.smooth, by simp [(hφ.comp_hasFDerivAt w h.hasFDerivAt).fderiv, h.eq]⟩

theorem sum {n : Type} [Fintype n] {f : n → ℂ → ℝ} {a : n → ℝ}
    (h : ∀ i, HasDirDeriv (f i) (a i) w v) : HasDirDeriv (fun y => ∑ i, f i y) (∑ i, a i) w v :=
  ⟨.sum fun i _ => (h i).smooth, by
    rw [(HasFDerivAt.fun_sum fun i _ => (h i).hasFDerivAt).fderiv]
    simp [(h _).eq]⟩

theorem prod {n : Type} [Fintype n] [DecidableEq n] {f : n → ℂ → ℝ} {a : n → ℝ}
    (h : ∀ i, HasDirDeriv (f i) (a i) w v) :
    HasDirDeriv (fun y => ∏ i, f i y) (∑ i, ∏ j, if j = i then a j else f j w) w v := by
  refine ⟨contDiffAt_prod fun i _ => (h i).smooth, ?_⟩
  rw [(HasFDerivAt.finsetProd fun i _ => (h i).hasFDerivAt).fderiv]
  simp [(h _).eq, Finset.prod_ite, Finset.filter_eq', Finset.filter_ne', mul_comm]

theorem of_analyticAt {F : ℂ → ℂ} (h : AnalyticAt ℂ F w) (L : ℂ →L[ℝ] ℝ) :
    HasDirDeriv (L ∘ F) (L (v * deriv F w)) w v :=
  ⟨L.contDiff.contDiffAt.comp w (h.contDiffAt.restrict_scalars ℝ), by
    simp [(L.hasFDerivAt.comp w h.differentiableAt.hasDerivAt.complexToReal_fderiv).fderiv,
      mul_comm]⟩

theorem second (h : ∀ᶠ y in 𝓝 w, HasDirDeriv f (g y) y v) (v' : ℂ) :
    HasDirDeriv g (fderiv ℝ (fderiv ℝ f) w v' v) w v' := by
  have smooth : ContDiffAt ℝ ∞ (fderiv ℝ f) w := h.self_of_nhds.smooth.fderiv_right (by simp)
  refine congr ⟨smooth.clm_apply contDiffAt_const, ?_⟩ (h.mono fun y hy => hy.eq.symm)
  simp [fderiv_clm_apply (smooth.differentiableAt (by simp)) (differentiableAt_const v)]

end HasDirDeriv

variable {l m n o : Type}

def HasMatDeriv (A : ℂ → Matrix m n ℝ) (A' : Matrix m n ℝ) (w v : ℂ) : Prop :=
  ∀ i j, HasDirDeriv (fun y => A y i j) (A' i j) w v

namespace HasMatDeriv

section rectangular
variable {A B C : ℂ → Matrix m n ℝ} {A' B' : Matrix m n ℝ}

theorem congr_deriv (h : HasMatDeriv A A' w v) (e : A' = B') : HasMatDeriv A B' w v := e ▸ h

theorem congr (h : HasMatDeriv A A' w v) (e : B =ᶠ[𝓝 w] A) : HasMatDeriv B A' w v :=
  fun i j => (h i j).congr (e.mono fun _ hy => congrFun₂ hy i j)

theorem unique (h : HasMatDeriv A A' w v) (k : HasMatDeriv A B' w v) : A' = B' :=
  Matrix.ext fun i j => (h i j).eq.symm.trans (k i j).eq

theorem const (A : Matrix m n ℝ) : HasMatDeriv (fun _ => A) 0 w v := fun _ _ => .const _

theorem neg (h : HasMatDeriv A A' w v) : HasMatDeriv (fun y => -A y) (-A') w v :=
  fun i j => (h i j).neg

theorem neg_dir (h : HasMatDeriv A A' w v) : HasMatDeriv A (-A') w (-v) :=
  fun i j => ⟨(h i j).smooth, by simp [(h i j).eq]⟩

theorem add (h : HasMatDeriv A A' w v) (k : HasMatDeriv B B' w v) :
    HasMatDeriv (fun y => A y + B y) (A' + B') w v := fun i j => (h i j).add (k i j)

theorem sub (h : HasMatDeriv A A' w v) (k : HasMatDeriv B B' w v) :
    HasMatDeriv (fun y => A y - B y) (A' - B') w v := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem transpose (h : HasMatDeriv A A' w v) : HasMatDeriv (fun y => (A y)ᵀ) A'ᵀ w v :=
  fun i j => h j i

theorem reindex (h : HasMatDeriv A A' w v) (e : m ≃ l) (e' : n ≃ o) :
    HasMatDeriv (fun y => (A y).reindex e e') (A'.reindex e e') w v := fun _ _ => h _ _

theorem mul [Fintype n] {B : ℂ → Matrix n l ℝ} {B'} (h : HasMatDeriv A A' w v)
    (k : HasMatDeriv B B' w v) : HasMatDeriv (fun y => A y * B y) (A' * B w + A w * B') w v :=
  fun i j => (HasDirDeriv.sum fun a => (h i a).mul (k a j)).congr_deriv Finset.sum_add_distrib

theorem kronecker {B : ℂ → Matrix l o ℝ} {B'} (h : HasMatDeriv A A' w v)
    (k : HasMatDeriv B B' w v) : HasMatDeriv (fun y => A y ⊗ₖ B y) (A' ⊗ₖ B w + A w ⊗ₖ B') w v :=
  fun i j => (h i.1 j.1).mul (k i.2 j.2)

theorem fromBlocks {D : ℂ → Matrix m n ℝ} {C' D'} (hA : HasMatDeriv A A' w v)
    (hB : HasMatDeriv B B' w v) (hC : HasMatDeriv C C' w v) (hD : HasMatDeriv D D' w v) :
    HasMatDeriv (fun y => .fromBlocks (A y) (B y) (C y) (D y)) (.fromBlocks A' B' C' D') w v := by
  rintro (i | i) (j | j)
  exacts [hA i j, hB i j, hC i j, hD i j]

theorem blockDiagonal [DecidableEq o] {A : o → ℂ → Matrix m n ℝ} {A' : o → Matrix m n ℝ}
    (h : ∀ k, HasMatDeriv (A k) (A' k) w v) :
    HasMatDeriv (fun y => .blockDiagonal fun k => A k y) (.blockDiagonal A') w v := by
  intro i j
  simp only [blockDiagonal_apply]
  split_ifs
  exacts [h _ _ _, .const 0]

theorem exists_mixed {v' : ℂ} (h : ∀ᶠ y in 𝓝 w, HasMatDeriv A (B y) y v)
    (k : ∀ᶠ y in 𝓝 w, HasMatDeriv A (C y) y v') :
    ∃ T, HasMatDeriv B T w v' ∧ HasMatDeriv C T w v :=
  ⟨of fun i j => fderiv ℝ (fderiv ℝ fun y => A y i j) w v' v,
    fun i j => .second (h.mono fun _ hy => hy i j) v',
    fun i j => (HasDirDeriv.second (k.mono fun _ hy => hy i j) v).congr_deriv
      ((h.self_of_nhds i j).smooth.isSymmSndFDerivAt (by simp) v v')⟩

end rectangular

variable [Fintype n] {A : ℂ → Matrix n n ℝ} {A' : Matrix n n ℝ}

theorem trace (h : HasMatDeriv A A' w v) : HasDirDeriv (fun y => (A y).trace) A'.trace w v :=
  .sum fun i => h i i

variable [DecidableEq n]

theorem det (h : HasMatDeriv A A' w v) :
    HasDirDeriv (fun y => (A y).det) ((A w).adjugate * A').trace w v := by
  have cramer : ((A w).adjugate * A').trace = ∑ i, ((A w).updateCol i (A'ᵀ i)).det := by
    simp only [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [cramer, det_apply']
  refine (HasDirDeriv.sum fun σ : Equiv.Perm n =>
    (HasDirDeriv.const _).mul (.prod fun i => h (σ i) i)).congr_deriv ?_
  rw [Finset.sum_comm]
  simp +contextual [Finset.mul_sum, updateCol_apply]

theorem inv (h : HasMatDeriv A A' w v) (hA : (A w).det ≠ 0) :
    HasMatDeriv (fun y => (A y)⁻¹) (-((A w)⁻¹ * A' * (A w)⁻¹)) w v := by
  obtain ⟨B, hB⟩ : ∃ B, HasMatDeriv (fun y => (A y)⁻¹) B w v := by
    refine ⟨of fun i j => fderiv ℝ (fun y => (A y)⁻¹ i j) w v, fun i j => ⟨?_, rfl⟩⟩
    simp only [inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv, smul_eq_mul]
    refine (h.det.smooth.inv hA).mul (det (A' := A'.updateRow j 0) (v := v) fun a b => ?_).smooth
    simp only [updateRow_apply]
    split_ifs
    exacts [.const _, h a b]
  have := (hB.mul h).unique <| (const 1).congr <|
    (h.det.smooth.continuousAt.eventually_ne hA).mono fun y hy => nonsing_inv_mul _ hy.isUnit
  rwa [← neg_mul, ← eq_neg_of_add_eq_zero_left this, mul_nonsing_inv_cancel_right _ _ hA.isUnit]

end HasMatDeriv

end MainClauses.AnabelianReciprocity.ProP.Index.Hodge
