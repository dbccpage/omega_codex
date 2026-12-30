import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.CoordinatesNearOne
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

theorem expUnit_val₂ (M : Matrix (Fin r) (Fin r) ℂ) : (eU M : Matrix (Fin r) (Fin r) ℂ) = NormedSpace.exp M :=
  IsUnit.unit_spec _

def uP (L : List (I0 r)) (τ : I0 r → ℝ) : GL (Fin r) ℂ := L.foldr (fun b p => p * eU (((τ b : ℝ) : ℂ) • RealBasisMatrix b)) 1

theorem uP_val (L : List (I0 r)) (τ : I0 r → ℝ) : (uP L τ : Matrix (Fin r) (Fin r) ℂ) = PhL L τ := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [uP, PhL, List.foldr_cons, Units.val_mul] at ih ⊢
    rw [ih, expUnit_val₂, Complex.coe_smul]
    rfl

theorem oneParameterProduct_single (w : W) (L : List (I0 r)) (τ : I0 r → ℝ) :
    OneParameterProduct₃ (L.map fun b => (w, b)) (fun a => τ a.2) = Pi.mulSingle w (uP L τ) := by
  induction L with
  | nil => simp [OneParameterProduct₃, uP]
  | cons b L ih =>
    simp only [List.map_cons, OneParameterProduct₃, uP, List.foldr_cons] at ih ⊢
    rw [ih, Q, Pi.mulSingle_mul]

def lw (w : W) : List (W × I0 r) := (lI r).map fun b => (w, b)

theorem hasDerivAt_exp_direction_sum {H : ComplexGLProduct W r → ℂ} (hH : C1 H) (z : ComplexGLProduct W r) (w : W) (Z : Matrix (Fin r) (Fin r) ℂ) :
    HasDerivAt (fun t : ℝ => H (z * Pi.mulSingle w (eU ((t : ℂ) • Z))))
      (∑ b : I0 r, (realImagCoordinates Z b : ℂ) * dr (w, b) H z) 0 := by
  have hγ := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hγ
  have hγ0 : NormedSpace.exp ((0 : ℝ) • Z) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
  have hτ : HasDerivAt (fun t : ℝ => psi r (NormedSpace.exp (t • Z))) ((RealCoordinateEquiv r).symm Z) 0 :=
    (psi_strict r).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm
  have hτ0 : psi r (NormedSpace.exp ((0 : ℝ) • Z)) = 0 := by rw [hγ0, psi_one]
  have he : HasDerivAt (fun t : ℝ => fun a : W × I0 r => psi r (NormedSpace.exp (t • Z)) a.2)
      (fun a : W × I0 r => (RealCoordinateEquiv r).symm Z a.2) 0 := hasDerivAt_pi.2 fun a => (hasDerivAt_pi.1 hτ) a.2
  have hk := kf hH z (lw w)
  have he0 : (fun a : W × I0 r => psi r (NormedSpace.exp ((0:ℝ) • Z)) a.2) = 0 := by
    funext a; rw [hτ0]; rfl
  have hc := hk.comp_hasDerivAt_of_eq (0 : ℝ) he he0.symm
  have hev : ∀ᶠ t : ℝ in 𝓝 0, PhL (lI r) (psi r (NormedSpace.exp (t • Z))) = NormedSpace.exp (t • Z) := by
    have hcont : Continuous (fun t : ℝ => NormedSpace.exp (t • Z)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have := hcont.continuousAt (x := 0)
    rw [ContinuousAt, hγ0] at this
    exact this.eventually (psi_right r)
  refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev] with t ht
    show H (z * Pi.mulSingle w (eU ((t : ℂ) • Z))) = H (z * OneParameterProduct₃ (lw w) fun a => psi r (NormedSpace.exp (t • Z)) a.2)
    rw [lw, oneParameterProduct_single]
    congr 3
    ext : 1
    rw [uP_val, ht, expUnit_val₂, Complex.coe_smul]
  · simp only [lw, List.map_map]
    have hsum : ∀ (L : List (I0 r)) (v : W × I0 r → ℝ),
        ((L.map ((fun b => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : W × I0 r => ℝ) b).smulRight
          (dr b H z)) ∘ fun b => (w, b))).sum) v =
          (L.map fun b => (v (w, b) : ℂ) * dr (w, b) H z).sum := by
      intro L v
      induction L with
      | nil => simp
      | cons b L ih =>
        simp only [List.map_cons, List.sum_cons, ContinuousLinearMap.add_apply, ih]
        simp [Complex.real_smul]
    rw [hsum, lI, Finset.sum_map_toList]
    rfl

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
