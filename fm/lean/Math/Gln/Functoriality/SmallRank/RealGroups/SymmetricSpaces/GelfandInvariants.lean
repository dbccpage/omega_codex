import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.CasimirTensors
open Matrix Complex Module
open scoped Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc
variable {n d : ℕ} {ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ}

theorem der_at (h : Alg ξ) (U : Matrix (Fin n) (Fin n) ℂ) (v : Fin d → ℂ) (i) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => (ξ (matrixExpGL U t) *ᵥ v) i) ((ξ (matrixExpGL U t₀) *ᵥ (dX ξ U *ᵥ v)) i) t₀ := by
  have l : ∀ c, HasDerivAt (fun s : ℝ => (ξ (matrixExpGL U s) *ᵥ v) c) ((dX ξ U *ᵥ v) c) 0 := fun c => by
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun e _ => (h.has U c e).mul_const _
  have e : ∀ t : ℝ, (ξ (matrixExpGL U t) *ᵥ v) i = ∑ c, ξ (matrixExpGL U t₀) i c * (ξ (matrixExpGL U (t - t₀)) *ᵥ v) c := fun t => by
    have : matrixExpGL U t = matrixExpGL U t₀ * matrixExpGL U (t - t₀) := by rw [← expG_add]; congr 1; ring
    rw [this, map_mul, ← mulVec_mulVec]; rfl
  have q : ∀ c, HasDerivAt (fun t : ℝ => (ξ (matrixExpGL U (t - t₀)) *ᵥ v) c) ((dX ξ U *ᵥ v) c) t₀ := fun c => by
    exact HasDerivAt.comp_sub_const (f := fun s : ℝ => (ξ (matrixExpGL U s) *ᵥ v) c) t₀ t₀ (by simpa using l c)
  refine (HasDerivAt.fun_sum fun c _ => (q c).const_mul (ξ (matrixExpGL U t₀) i c)).congr_of_eventuallyEq
    (.of_forall e) |>.congr_deriv ?_
  rfl

theorem int_of (h : Alg ξ) (a : Fin n) {v : Fin d → ℂ} {z : ℂ} (hv : v ≠ 0)
    (he : dX ξ (single a a 1) *ᵥ v = z • v) : ∃ m : ℤ, z = m := by
  set c : ℂ := 2 * Real.pi * I * z with hc
  set U : Matrix (Fin n) (Fin n) ℂ := (2 * Real.pi * I : ℂ) • single a a 1 with hU
  have hD : dX ξ U *ᵥ v = c • v := by
    rw [hU, dX_smul h, smul_mulVec, he, smul_smul]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hi' : v i ≠ 0 := hi
  let φ : ℝ → ℂ := fun t => Complex.exp (-(c * t)) * (ξ (matrixExpGL U t) *ᵥ v) i
  have hd : ∀ t, HasDerivAt φ 0 t := fun t => by
    have e1 : HasDerivAt (fun t : ℝ => Complex.exp (-(c * t))) (Complex.exp (-(c * t)) * (-c)) t := by
      have : HasDerivAt (fun t : ℝ => -(c * t)) (-c) t := by
        simpa using (((hasDerivAt_id t).ofReal_comp).const_mul c).fun_neg
      exact this.cexp
    have := e1.mul (der_at h U v i t)
    refine this.congr_deriv ?_
    rw [hD, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hconst : φ 1 = φ 0 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  have g1 : matrixExpGL U 1 = 1 := Units.ext (by
    rw [expG_val, Units.val_one, RCLike.ofReal_one, one_smul, hU]
    have : (2 * Real.pi * I : ℂ) • (single a a 1 : Matrix (Fin n) (Fin n) ℂ) =
        diagonal fun b => if b = a then (2 * Real.pi * I : ℂ) else 0 := by
      ext x y
      by_cases hxy : x = y
      · subst hxy
        by_cases hxa : x = a
        · subst hxa; simp [single_apply]
        · simp [single_apply, hxa, Ne.symm hxa]
      · simp [hxy, single_apply, diagonal_apply_ne _ hxy]; intro h1 h2; exact absurd (h1.symm.trans h2) hxy
    rw [this, Matrix.exp_diagonal, ← diagonal_one]
    congr 1; funext b
    rw [Pi.coe_exp]
    by_cases hb : b = a
    · simp only [hb, if_true]; rw [← Complex.exp_eq_exp_ℂ]; exact Complex.exp_two_pi_mul_I
    · simp [hb])
  simp only [φ, g1, expG_zero, map_one, one_mulVec, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero, one_mul] at hconst
  have h2 := mul_right_cancel₀ hi' (hconst.trans (one_mul _).symm)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h2
  refine ⟨-m, ?_⟩
  have hp : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  apply mul_left_cancel₀ hp
  push_cast
  rw [hc] at hm
  linear_combination -hm

theorem trace_pow_dual_gelfand_invariant {a : Fin n → ℤ} (h : DefiniteUnitaryGroup.IsHighestWeightRep a ξ) (m : ℕ) :
    ((of fun x y => -(dX ξ (single x y 1))ᵀ : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ)) ^ m).trace =
      UnitaryWhittaker.pp (fun i => -((a i : ℂ) + rhoB n i)) m • 1 := by
  let ψ : (Matrix (Fin d) (Fin d) ℂ)ᵐᵒᵖ →+* Matrix (Fin d) (Fin d) ℂ :=
    { toFun := fun x => (MulOpposite.unop x)ᵀ
      map_one' := by simp
      map_mul' := fun x y => by simp [transpose_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hψ : ∀ x, ψ x = (MulOpposite.unop x)ᵀ := fun _ => rfl
  have e : (of fun x y => -(dX ξ (single x y 1))ᵀ : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ)) =
      (OppositeTranspose (-(MatrixUnitDerivativeMatrix ξ)ᵀ)).map ψ := by
    ext1 x y
    rw [Matrix.map_apply, Ps_neg, hψ, MulOpposite.unop_op]
    simp [MatrixUnitDerivativeMatrix]
  have e2 : ((OppositeTranspose (-(MatrixUnitDerivativeMatrix ξ)ᵀ)).map ψ) ^ m = ((OppositeTranspose (-(MatrixUnitDerivativeMatrix ξ)ᵀ)) ^ m).map ψ := (map_pow ψ.mapMatrix (OppositeTranspose (-(MatrixUnitDerivativeMatrix ξ)ᵀ)) m).symm
  have e3 : ∀ M : Matrix (Fin n) (Fin n) (Matrix (Fin d) (Fin d) ℂ)ᵐᵒᵖ, (M.map ψ).trace = ψ M.trace :=
    fun M => (AddMonoidHom.map_trace ψ M).symm
  rw [e, e2, ← Ps_pow, e3, Ps_tr, val_dual h m]
  rw [hψ, MulOpposite.unop_op, transpose_smul, transpose_one]
end UnitaryBaseChange.Wt
