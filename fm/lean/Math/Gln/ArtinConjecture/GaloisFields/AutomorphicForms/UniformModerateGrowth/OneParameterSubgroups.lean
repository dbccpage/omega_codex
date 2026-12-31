import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key06
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

abbrev ComplexGLProduct (W : Type) (r : ℕ) := W → GL (Fin r) ℂ
abbrev I0 (r : ℕ) := Fin r × Fin r × Bool

def RealBasisMatrix (b : I0 r) : Matrix (Fin r) (Fin r) ℂ := Matrix.single b.1 b.2.1 (if b.2.2 = true then Complex.I else 1)
def eU (M : Matrix (Fin r) (Fin r) ℂ) : GL (Fin r) ℂ := (Matrix.isUnit_exp M).unit
def Q (a : W × I0 r) (t : ℝ) : ComplexGLProduct W r := Pi.mulSingle a.1 (eU ((t : ℂ) • RealBasisMatrix a.2))
def dr (a : W × I0 r) (H : ComplexGLProduct W r → ℂ) (y : ComplexGLProduct W r) : ℂ := deriv (fun t : ℝ => H (y * Q a t)) 0
def iteratedBasisDeriv (l : List (W × I0 r)) (H : ComplexGLProduct W r → ℂ) : ComplexGLProduct W r → ℂ := l.foldr (fun a f => dr a f) H
def C1 (H : ComplexGLProduct W r → ℂ) : Prop := (∀ a y, DifferentiableAt ℝ (fun t => H (y * Q a t)) 0) ∧ ∀ a, Continuous (dr a H)
def IsSmoothAlongBasis (H : ComplexGLProduct W r → ℂ) : Prop := ∀ l : List (W × I0 r), Continuous (iteratedBasisDeriv l H) ∧
  ∀ a y, DifferentiableAt ℝ (fun t => iteratedBasisDeriv l H (y * Q a t)) 0
def OneParameterProduct₃ (l : List (W × I0 r)) (τ : W × I0 r → ℝ) : ComplexGLProduct W r := l.foldr (fun b p => p * Q b (τ b)) 1

theorem expUnit_add_smul (M : Matrix (Fin r) (Fin r) ℂ) (s t : ℝ) :
    eU (((s + t : ℝ) : ℂ) • M) = eU ((s : ℂ) • M) * eU ((t : ℂ) • M) := by
  ext : 1
  simp only [eU, IsUnit.unit_spec, Units.val_mul]
  rw [Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ ((Commute.refl M).smul_left _ |>.smul_right _)

theorem expUnit_zero_smul (M : Matrix (Fin r) (Fin r) ℂ) : eU ((0 : ℂ) • M) = 1 := by
  ext : 1; simp [eU]

theorem Q_add (a : W × I0 r) (s t : ℝ) : Q a (s + t) = Q a s * Q a t := by
  simp only [Q, expUnit_add_smul, Pi.mulSingle_mul]

theorem Q_zero (a : W × I0 r) : Q a 0 = 1 := by
  simp only [Q, Complex.ofReal_zero, expUnit_zero_smul, Pi.mulSingle_one]

theorem continuous_expUnit_smul (X : Matrix (Fin r) (Fin r) ℂ) : Continuous (fun t : ℝ => eU ((t : ℂ) • X)) :=
  ArtinGaloisProofs.BoundedMeasurableKey.unit_cont X

theorem Q_cont (a : W × I0 r) : Continuous (Q a) :=
  (continuous_mulSingle a.1).comp (continuous_expUnit_smul (RealBasisMatrix a.2))

theorem continuous_oneParameterProduct (l : List (W × I0 r)) : Continuous (OneParameterProduct₃ l) := by
  induction l with
  | nil => exact continuous_const
  | cons b l ih => exact ih.mul ((Q_cont b).comp (continuous_apply b))

theorem oneParameterProduct_zero (l : List (W × I0 r)) : OneParameterProduct₃ l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [OneParameterProduct₃, List.foldr_cons] at ih ⊢; rw [ih, Pi.zero_apply, Q_zero, mul_one]

theorem hasDerivAt_along_oneParameterSubgroup {H : ComplexGLProduct W r → ℂ} (hH : C1 H) (a : W × I0 r) (g : ComplexGLProduct W r) (s : ℝ) :
    HasDerivAt (fun t => H (g * Q a t)) (dr a H (g * Q a s)) s := by
  have h0 : HasDerivAt (fun u => H (g * Q a s * Q a u)) (dr a H (g * Q a s)) (s - s) := by
    rw [sub_self]; exact (hH.1 a (g * Q a s)).hasDerivAt
  have := h0.comp_sub_const s s
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show H (g * Q a t) = H (g * Q a s * Q a (t - s))
  rw [mul_assoc, ← Q_add, add_sub_cancel]

theorem mv {H : ComplexGLProduct W r → ℂ} (hH : C1 H) (a : W × I0 r) (g : ComplexGLProduct W r) (τ : ℝ) (D : ℂ) (η : ℝ)
    (hb : ∀ s ∈ Set.uIcc 0 τ, ‖dr a H (g * Q a s) - D‖ ≤ η) :
    ‖H (g * Q a τ) - H g - (τ : ℂ) * D‖ ≤ η * |τ| := by
  have hf : ∀ s ∈ Set.uIcc (0:ℝ) τ, HasDerivWithinAt (fun s : ℝ => H (g * Q a s) - (s : ℂ) * D)
      (dr a H (g * Q a s) - D) (Set.uIcc 0 τ) s := fun s _ => by
    have h1 := hasDerivAt_along_oneParameterSubgroup hH a g s
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * D) D s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const D)
    exact (h1.sub h2).hasDerivWithinAt
  have := (convex_uIcc (0:ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le hf hb Set.left_mem_uIcc
    Set.right_mem_uIcc
  simp only [Q_zero, mul_one, Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs] at this
  rw [show H (g * Q a τ) - H g - (τ : ℂ) * D = H (g * Q a τ) - (τ : ℂ) * D - H g by ring]
  exact this

theorem mv0 {H : ComplexGLProduct W r → ℂ} (hH : C1 H) (a : W × I0 r) (g : ComplexGLProduct W r) (τ : ℝ) (M : ℝ)
    (hb : ∀ s ∈ Set.uIcc 0 τ, ‖dr a H (g * Q a s)‖ ≤ M) : ‖H (g * Q a τ) - H g‖ ≤ M * |τ| := by
  have := mv hH a g τ 0 M (fun s hs => by simpa using hb s hs)
  simpa using this

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
