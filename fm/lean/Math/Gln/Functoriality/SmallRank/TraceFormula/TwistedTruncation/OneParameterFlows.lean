import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LeviProjection
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LeviCovering
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.PolygonDifferentiability
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.ChainMapBound
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Folding
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.ParabolicSupport
section
open NumberField Matrix Module Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open UnitaryLift (stU outerInvolution_mul outerInvolution_inv outerInvolution_inv_apply)
variable {N : ℕ} {I : Finset ℕ}
abbrev ComplexSquareMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
theorem oneParameterExp_add (Y : ComplexSquareMatrix N) (s t : ℝ) : AutomorphicRepresentationsGL.matrixExpGL Y (s + t) = AutomorphicRepresentationsGL.matrixExpGL Y s * AutomorphicRepresentationsGL.matrixExpGL Y t := by
  refine Units.ext ?_
  rw [Units.val_mul, oneParameterExp_val, oneParameterExp_val, oneParameterExp_val]
  push_cast
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl Y).smul_left _).smul_right _
theorem oneParameterExp_zero (Y : ComplexSquareMatrix N) : AutomorphicRepresentationsGL.matrixExpGL Y 0 = 1 := by
  refine Units.ext ?_
  rw [oneParameterExp_val]; simp
abbrev HDm (f : ℝ → ComplexSquareMatrix N) (f' : ComplexSquareMatrix N) (x : ℝ) : Prop :=
  @HasDerivAt ℝ _ (ComplexSquareMatrix N) Matrix.linftyOpNormedRing.toAddCommGroup (NormedAlgebra.toNormedSpace (ComplexSquareMatrix N)).toModule
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ f f' x
theorem hasDeriv_matrix_exp_smul (Y : ComplexSquareMatrix N) (s : ℝ) :
    HDm (fun u : ℝ => NormedSpace.exp ((u : ℂ) • Y)) (NormedSpace.exp ((s : ℂ) • Y) * Y) s := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y s
  have e : (fun u : ℝ => NormedSpace.exp ((u : ℂ) • Y)) = fun u : ℝ => NormedSpace.exp (u • Y) := by
    funext u; rw [Complex.coe_smul]
  rw [e, Complex.coe_smul]
  exact h
theorem continuous_oneParameterExp (Y : ComplexSquareMatrix N) : Continuous (AutomorphicRepresentationsGL.matrixExpGL Y) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact continuous_iff_continuousAt.2 fun s => (hasDeriv_matrix_exp_smul Y s).continuousAt
  · have : (fun s => ((AutomorphicRepresentationsGL.matrixExpGL Y s)⁻¹ : GC N).val) = (fun s => NormedSpace.exp (((s : ℝ) : ℂ) • Y)) ∘ (fun s : ℝ => -s) := by
      funext s
      rw [oneParameterExp_inv_val]; rfl
    show Continuous fun s => ((AutomorphicRepresentationsGL.matrixExpGL Y s)⁻¹ : GC N).val
    rw [this]
    exact (continuous_iff_continuousAt.2 fun s => (hasDeriv_matrix_exp_smul Y s).continuousAt).comp continuous_neg
theorem blockDiagonal_oneParameterExp {Y : ComplexSquareMatrix N} (h : inM I Y) (s : ℝ) : isBlockDiagonalFor I (AutomorphicRepresentationsGL.matrixExpGL Y s).val := by
  have comm : ∀ c : ℕ, Commute Y (diagonal fun a : Fin N => if bk I a = c then (1 : ℂ) else 0) := fun c => by
    ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases e : bk I a = bk I b
    · simp [e]
    · simp only [h a b e, zero_mul, mul_zero]
  intro a b e
  have c1 : Commute (diagonal fun a' : Fin N => if bk I a' = bk I b then (1 : ℂ) else 0) (NormedSpace.exp ((s : ℂ) • Y)) :=
    Commute.exp_right (((comm (bk I b)).symm).smul_right _) 
  have := congrFun (congrFun c1.eq a) b
  rw [mul_diagonal, diagonal_mul] at this
  simp only [e, if_false, if_true, zero_mul, mul_one] at this
  exact this.symm
def pth (Y : ComplexSquareMatrix N) (y : GC N) (s : ℝ) : GC N := (TwistedTraceFormula.thJ (AutomorphicRepresentationsGL.matrixExpGL Y s))⁻¹ * y * AutomorphicRepresentationsGL.matrixExpGL Y s
theorem twistInvolution_mul (a b : GC N) : TwistedTraceFormula.thJ (a * b) = TwistedTraceFormula.thJ a * TwistedTraceFormula.thJ b := by
  simp only [localInvolution_eq_revStarInv, outerInvolution_mul]
theorem pth_zero (Y : ComplexSquareMatrix N) (y : GC N) : pth Y y 0 = y := by
  have : TwistedTraceFormula.thJ (1 : GC N) = 1 := by rw [localInvolution_eq_revStarInv]; exact UnitaryLift.outerInvolution_one
  simp [pth, oneParameterExp_zero, this]
theorem pth_add (Y : ComplexSquareMatrix N) (y : GC N) (s t : ℝ) : pth Y y (s + t) = pth Y (pth Y y s) t := by
  simp only [pth, oneParameterExp_add, twistInvolution_mul, _root_.mul_inv_rev, mul_assoc]
def ReversedConjTransposeLinear (N : ℕ) : ComplexSquareMatrix N →ₗ[ℝ] ComplexSquareMatrix N where
  toFun A := (Aᴴ).submatrix Fin.rev Fin.rev
  map_add' A B := by ext a b; simp
  map_smul' c A := by ext a b; simp
def ReversedConjTransposeCLM (N : ℕ) : ComplexSquareMatrix N →L[ℝ] ComplexSquareMatrix N := LinearMap.toContinuousLinearMap (ReversedConjTransposeLinear N)
theorem twistInvolution_inv_val (g : GC N) : ((TwistedTraceFormula.thJ g)⁻¹).val = ReversedConjTransposeCLM N g.val := by
  ext a b
  rw [localInvolution_eq_revStarInv, outerInvolution_inv_apply]
  rfl
theorem pth_val (Y : ComplexSquareMatrix N) (y : GC N) (s : ℝ) :
    (pth Y y s).val = ReversedConjTransposeCLM N (NormedSpace.exp ((s : ℂ) • Y)) * y.val * NormedSpace.exp ((s : ℂ) • Y) := by
  simp only [pth, Units.val_mul, twistInvolution_inv_val, oneParameterExp_val]
def dP (Y x : ComplexSquareMatrix N) : ComplexSquareMatrix N := ReversedConjTransposeCLM N Y * x + x * Y
theorem reversedConjTransposeCLM_one : ReversedConjTransposeCLM N 1 = 1 := by
  ext a b
  show ((1 : ComplexSquareMatrix N)ᴴ).submatrix Fin.rev Fin.rev a b = _
  by_cases e : a = b
  · subst e; simp
  · simp [e]
theorem pth_der (Y : ComplexSquareMatrix N) (y : GC N) : HDm (fun s => (pth Y y s).val) (dP Y y.val) 0 := by
  have h := hasDeriv_matrix_exp_smul Y 0
  have e0 : NormedSpace.exp (((0 : ℝ) : ℂ) • Y) = 1 := by simp
  rw [e0, one_mul] at h
  have h1 := (ReversedConjTransposeCLM N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have h2 := (h1.mul_const y.val).mul h
  have e : (fun s => (pth Y y s).val) = fun s : ℝ => ReversedConjTransposeCLM N (NormedSpace.exp ((s : ℂ) • Y)) * y.val * NormedSpace.exp ((s : ℂ) • Y) :=
    funext fun s => pth_val Y y s
  have e1 : dP Y y.val = (ReversedConjTransposeCLM N Y * y.val) * NormedSpace.exp (((0 : ℝ) : ℂ) • Y) + (ReversedConjTransposeCLM N (NormedSpace.exp (((0 : ℝ) : ℂ) • Y)) * y.val) * Y := by
    rw [e0, reversedConjTransposeCLM_one]
    simp [dP]
  rw [e, e1]
  exact h2
theorem pth_cont (Y : ComplexSquareMatrix N) : Continuous fun p : GC N × ℝ => pth Y p.1 p.2 := by
  have c : Continuous fun g : GC N => TwistedTraceFormula.thJ g := by
    have : (fun g : GC N => TwistedTraceFormula.thJ g) = stU := funext localInvolution_eq_revStarInv
    rw [this]; exact UnitaryLift.continuous_outerInvolution
  exact ((c.comp ((continuous_oneParameterExp Y).comp continuous_snd)).inv.mul continuous_fst).mul ((continuous_oneParameterExp Y).comp continuous_snd)
theorem continuous_twistedFlow (Y : ComplexSquareMatrix N) (x : GC N) : Continuous fun s => pth Y x s := by
  have c : Continuous fun g : GC N => TwistedTraceFormula.thJ g := by
    have : (fun g : GC N => TwistedTraceFormula.thJ g) = stU := funext localInvolution_eq_revStarInv
    rw [this]; exact UnitaryLift.continuous_outerInvolution
  exact ((c.comp (continuous_oneParameterExp Y)).inv.mul continuous_const).mul (continuous_oneParameterExp Y)
section sm
variable {f : GC N → ℂ}
theorem sm0 (h : IsSmoothAlongLevi (N := N) ∅ f) (x : GC N) : ∃ F : ComplexSquareMatrix N → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧ ∀ᶠ y : GC N in 𝓝 x, f y = F y.val := by
  obtain ⟨F, hF, e⟩ := h x fun a b hab => absurd (by simp [bk]) hab
  exact ⟨F, hF, e.mono fun y hy => hy fun a b hab => absurd (by simp [bk]) hab⟩
theorem loc_der (Y : ComplexSquareMatrix N) {x : GC N} {F : ComplexSquareMatrix N → ℂ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (e : ∀ᶠ y : GC N in 𝓝 x, f y = F y.val) :
    HasDerivAt (fun s => f (pth Y x s)) (fderiv ℝ F x.val (dP Y x.val)) 0 := by
  have hd := (hF.differentiable (by simp)).differentiableAt (x := x.val) |>.hasFDerivAt
  have h0 : (pth Y x 0).val = x.val := by rw [pth_zero]
  have hd' : HasFDerivAt F (fderiv ℝ F x.val) ((fun s => (pth Y x s).val) 0) := by
    show HasFDerivAt F _ ((pth Y x 0).val)
    rw [h0]; exact hd
  have h1 := hd'.comp_hasDerivAt (0 : ℝ) (pth_der Y x)
  refine h1.congr_of_eventuallyEq ?_
  have t : Tendsto (fun s => pth Y x s) (𝓝 0) (𝓝 x) := by
    have := (continuous_twistedFlow Y x).tendsto 0
    rw [pth_zero] at this
    exact this
  exact (t.eventually e)
theorem isSmoothAlongLevi_derivative (h : IsSmoothAlongLevi (N := N) ∅ f) (Y : (SymmetricComplexGL N).g) (x : GC N) :
    HasDerivAt (fun s => f (pth Y.1 x s)) (twJ Y f x) 0 := by
  obtain ⟨F, hF, e⟩ := sm0 h x
  have := loc_der Y.1 hF e
  have e2 : twJ Y f x = deriv (fun s => f (pth Y.1 x s)) 0 := rfl
  rw [e2, this.deriv]
  exact this
theorem tw_cont (h : IsSmoothAlongLevi (N := N) ∅ f) (Y : (SymmetricComplexGL N).g) : Continuous (twJ Y f) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨F, hF, e⟩ := sm0 h x
  have ev : ∀ᶠ y : GC N in 𝓝 x, twJ Y f y = fderiv ℝ F y.val (dP Y.1 y.val) :=
    e.eventually_nhds.mono fun y hy => by
      have e2 : twJ Y f y = deriv (fun s => f (pth Y.1 y s)) 0 := rfl
      rw [e2, (loc_der Y.1 hF hy).deriv]
  refine ContinuousAt.congr ?_ (ev.mono fun y hy => hy.symm)
  have c1 : Continuous fun y : GC N => fderiv ℝ F y.val := (hF.continuous_fderiv (by simp)).comp Units.continuous_val
  have c2 : Continuous fun y : GC N => dP Y.1 y.val := by
    unfold dP
    exact (continuous_const.mul Units.continuous_val).add (Units.continuous_val.mul continuous_const)
  exact (c1.clm_apply c2).continuousAt
theorem isSmoothAlongLevi_derivative_at (h : IsSmoothAlongLevi (N := N) ∅ f) (Y : (SymmetricComplexGL N).g) (x : GC N) (s : ℝ) :
    HasDerivAt (fun u => f (pth Y.1 x u)) (twJ Y f (pth Y.1 x s)) s := by
  have h0 := isSmoothAlongLevi_derivative h Y (pth Y.1 x s)
  have e : (fun u => f (pth Y.1 x u)) = (fun u => f (pth Y.1 (pth Y.1 x s) u)) ∘ (fun u => u - s) := by
    funext u
    show f _ = f _
    rw [← pth_add]; congr 2; ring
  rw [e]
  exact HasDerivAt.comp_sub_const s s (by simpa using h0)
theorem flow_lip (h : IsSmoothAlongLevi (N := N) ∅ f) (Y : (SymmetricComplexGL N).g) {L0 : Set (GC N)} (hL : IsCompact L0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ L0, ∀ s : ℝ, |s| ≤ 1 → ‖f (pth Y.1 y s) - f y‖ ≤ L * |s| := by
  have cK : IsCompact ((fun p : GC N × ℝ => pth Y.1 p.1 p.2) '' (L0 ×ˢ Set.Icc (-1) 1)) :=
    (hL.prod isCompact_Icc).image (pth_cont Y.1)
  obtain ⟨L, hL'⟩ := (cK.image (tw_cont h Y).norm).bddAbove
  refine ⟨max L 0, le_max_right _ _, fun y hy s hs => ?_⟩
  have hs' := abs_le.1 hs
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => f (pth Y.1 y u))
    (f' := fun u => twJ Y f (pth Y.1 y u)) (s := Set.Icc (-1 : ℝ) 1) (C := max L 0) (x := 0) (y := s)
    (fun u _ => (isSmoothAlongLevi_derivative_at h Y y u).hasDerivWithinAt)
    (fun u hu => (hL' ⟨_, ⟨(y, u), ⟨hy, hu⟩, rfl⟩, rfl⟩).trans (le_max_left _ _))
    (convex_Icc _ _) (by norm_num) hs'
  simpa [pth_zero] using this
end sm
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology UnitaryBaseChange.Sy
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
variable {N : ℕ} {I : Finset ℕ}
theorem trace_mul_hermitian_eq_inner {A B : ComplexSquareMatrix N} (hA : Aᴴ = A) (hB : Bᴴ = B) : (A * B).trace = ((ip A B : ℝ) : ℂ) := by
  have c : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA, hB, trace_mul_comm]
  have : (A * B).trace.im = 0 := by
    have := congrArg Complex.im c
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  apply Complex.ext
  · simp [ip, hA]
  · simpa using this
theorem bTr_add (X X' : ComplexSquareMatrix N) (c : ℕ) : bTr I (X + X') c = bTr I X c + bTr I X' c := by
  simp [bTr, Finset.sum_add_distrib]
theorem bTr_smul (r : ℝ) (X : ComplexSquareMatrix N) (c : ℕ) : bTr I (r • X) c = r • bTr I X c := by
  simp [bTr, Finset.smul_sum]
def PS (N : ℕ) (I : Finset ℕ) : Submodule ℝ (UnitaryBaseChange.Sy.E N) where
  carrier := {x | IsHermitianBlockOrthogonal I (toM x)}
  add_mem' {x y} hx hy := by
    refine ⟨?_, fun a b e => ?_, fun c hc => ?_⟩
    · simp only [map_add, conjTranspose_add, hx.1, hy.1]
    · simp only [map_add, Matrix.add_apply, hx.2.1 a b e, hy.2.1 a b e, add_zero]
    · simp only [map_add, bTr_add, hx.2.2 c hc, hy.2.2 c hc]
  zero_mem' := by
    refine ⟨by simp, fun a b e => by simp, fun c hc => by simp [bTr]⟩
  smul_mem' r x hx := by
    refine ⟨?_, fun a b e => ?_, fun c hc => ?_⟩
    · simp only [map_smul, conjTranspose_smul, hx.1]; simp
    · simp only [map_smul, Matrix.smul_apply, hx.2.1 a b e, smul_zero]
    · simp only [map_smul, bTr_smul, hx.2.2 c hc]
def bV (N : ℕ) (I : Finset ℕ) : OrthonormalBasis (Fin (finrank ℝ (PS N I))) ℝ (PS N I) := stdOrthonormalBasis ℝ (PS N I)
def LeviHermitianBasisMatrix (I : Finset ℕ) (j : Fin (finrank ℝ (PS N I))) : ComplexSquareMatrix N := toM (bV N I j).1
theorem Pp_Yp (j : Fin (finrank ℝ (PS N I))) : IsHermitianBlockOrthogonal I (LeviHermitianBasisMatrix I j) := (bV N I j).2
theorem ip_Yp_Yp (a b : Fin (finrank ℝ (PS N I))) : ip (LeviHermitianBasisMatrix I a) (LeviHermitianBasisMatrix I b) = if a = b then 1 else 0 := by
  rw [LeviHermitianBasisMatrix, LeviHermitianBasisMatrix, ← inner_eq, ← Submodule.coe_inner, orthonormal_iff_ite.1 (bV N I).orthonormal]
theorem sum_ip_smul_Yp {Z : ComplexSquareMatrix N} (hZ : IsHermitianBlockOrthogonal I Z) : ∑ j, ip (LeviHermitianBasisMatrix I j) Z • LeviHermitianBasisMatrix I j = Z := by
  have hz : toM.symm Z ∈ PS N I := by show IsHermitianBlockOrthogonal I (toM (toM.symm Z)); rwa [LinearEquiv.apply_symm_apply]
  have := congrArg (fun v : PS N I => toM (v : UnitaryBaseChange.Sy.E N)) ((bV N I).sum_repr' ⟨_, hz⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearEquiv.apply_symm_apply] at this
  conv_rhs => rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_inner, inner_eq, LinearEquiv.apply_symm_apply]; rfl
theorem eq_sum_trace_smul_Yp {A A' : ComplexSquareMatrix N} (hA : IsHermitianBlockOrthogonal I A) (hA' : IsHermitianBlockOrthogonal I A') :
    A + Complex.I • A' = ∑ j, (LeviHermitianBasisMatrix I j * (A + Complex.I • A')).trace • LeviHermitianBasisMatrix I j := by
  have e : ∀ j, (LeviHermitianBasisMatrix I j * (A + Complex.I • A')).trace = (ip (LeviHermitianBasisMatrix I j) A : ℂ) + Complex.I * (ip (LeviHermitianBasisMatrix I j) A' : ℂ) := fun j => by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, trace_mul_hermitian_eq_inner (Pp_Yp j).1 hA.1, trace_mul_hermitian_eq_inner (Pp_Yp j).1 hA'.1]
    rfl
  simp only [e, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, Complex.coe_smul, sum_ip_smul_Yp hA, sum_ip_smul_Yp hA']
def LeviHermitianBasisLie (I : Finset ℕ) (j : Fin (finrank ℝ (PS N I))) : (SymmetricComplexGL N).g := ⟨LeviHermitianBasisMatrix I j, Submodule.mem_top⟩
def fA (ψ : GC N → ComplexSquareMatrix N) (A : ComplexSquareMatrix N) (y : GC N) : ℂ := (A * ψ y).trace
section div
variable {ψ : GC N → ComplexSquareMatrix N} (hs : ∀ A : ComplexSquareMatrix N, IsSmoothAlongLevi (N := N) ∅ (fA ψ A))
include hs
theorem tw_lin (m : GC N) (f : GC N → ℂ) (hf : IsSmoothAlongLevi (N := N) ∅ f) {ι : Type} (t : Finset ι) (c : ι → ℝ) (X : ι → (SymmetricComplexGL N).g) (Z : (SymmetricComplexGL N).g)
    (hZ : Z.1 = ∑ i ∈ t, c i • (X i).1) : twJ Z f m = ∑ i ∈ t, (c i : ℂ) * twJ (X i) f m := by
  obtain ⟨F, hF, e⟩ := sm0 hf m
  have ev : ∀ W : (SymmetricComplexGL N).g, twJ W f m = fderiv ℝ F m.val (dP W.1 m.val) := fun W => by
    have e2 : twJ W f m = deriv (fun s => f (pth W.1 m s)) 0 := rfl
    rw [e2, (loc_der W.1 hF e).deriv]
  have dl : dP Z.1 m.val = ∑ i ∈ t, c i • dP (X i).1 m.val := by
    simp only [dP, hZ, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_add, Finset.sum_add_distrib, Matrix.smul_mul, Matrix.mul_smul]
  rw [ev, dl, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ev]
  simp
theorem tw_fn (m : GC N) (Z : (SymmetricComplexGL N).g) {ι : Type} (t : Finset ι) (c : ι → ℝ) (A : ι → ComplexSquareMatrix N) :
    twJ Z (fun y => ∑ i ∈ t, (c i : ℂ) * fA ψ (A i) y) m = ∑ i ∈ t, (c i : ℂ) * twJ Z (fA ψ (A i)) m := by
  have h : HasDerivAt (fun s => ∑ i ∈ t, (c i : ℂ) * fA ψ (A i) (pth Z.1 m s)) (∑ i ∈ t, (c i : ℂ) * twJ Z (fA ψ (A i)) m) 0 :=
    HasDerivAt.fun_sum fun i _ => (isSmoothAlongLevi_derivative (hs (A i)) Z m).const_mul _
  exact h.deriv
theorem divergence_eq_sum_leviHermitianBasis (hv : ∀ y : GC N, ∃ A A', IsHermitianBlockOrthogonal I A ∧ IsHermitianBlockOrthogonal I A' ∧ ψ y = A + Complex.I • A') (m : GC N) :
    dv ψ m = ∑ j, twJ (LeviHermitianBasisLie I j) (fA ψ (LeviHermitianBasisMatrix I j)) m := by
  have exp1 : ∀ (i : ιP N), fA ψ (HermitianBasisMatrix₂ i) = fun y => ∑ j ∈ Finset.univ, ((ip (HermitianBasisMatrix₂ i) (LeviHermitianBasisMatrix I j) : ℝ) : ℂ) * fA ψ (LeviHermitianBasisMatrix I j) y := fun i => by
    funext y
    obtain ⟨A, A', hA, hA', e⟩ := hv y
    have e2 := eq_sum_trace_smul_Yp hA hA'
    unfold fA
    rw [e]
    conv_lhs => rw [e2]
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, trace_smul, trace_mul_hermitian_eq_inner (hermitian_conjTranspose_Yv i) (Pp_Yp j).1, smul_eq_mul, mul_comm]
  have e1 : ∀ i : ιP N, twJ ((SymmetricComplexGL N).Y i) (fun y => (((SymmetricComplexGL N).Y i).1 * ψ y).trace) m =
      ∑ j, ((ip (HermitianBasisMatrix₂ i) (LeviHermitianBasisMatrix I j) : ℝ) : ℂ) * twJ ((SymmetricComplexGL N).Y i) (fA ψ (LeviHermitianBasisMatrix I j)) m := fun i => by
    have : (fun y => (((SymmetricComplexGL N).Y i).1 * ψ y).trace) = fA ψ (HermitianBasisMatrix₂ i) := rfl
    rw [this, exp1 i]
    exact tw_fn hs m _ _ _ _
  unfold dv
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (tw_lin hs m _ (hs _) Finset.univ (fun i => ip (HermitianBasisMatrix₂ i) (LeviHermitianBasisMatrix I j)) (fun i => (SymmetricComplexGL N).Y i) _ ?_).symm
  exact (sum_ip_smul_Yv_of_hermitian (Pp_Yp j).1).symm
end div
theorem bas : HermitianOrthonormalBasisExists := fun N I hI => by
  refine ⟨_, LeviHermitianBasisLie I, fun j => Pp_Yp j, fun a b => ?_, fun A A' hA hA' => eq_sum_trace_smul_Yp hA hA', fun ψ hs hv m _ => divergence_eq_sum_leviHermitianBasis hs hv m⟩
  show (LeviHermitianBasisMatrix I a * LeviHermitianBasisMatrix I b).trace = _
  rw [trace_mul_hermitian_eq_inner (Pp_Yp a).1 (Pp_Yp b).1, ip_Yp_Yp]
  split_ifs <;> simp
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LeviCovering
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {I : Finset ℕ}
def jH (w : AutomorphicRepresentationsGL.CP E) : BlockDiagonalSubgroup (N := N) I →* AdelicLeviType E N I where
  toFun g := ⟨AutomorphicRepresentationsGL.jC w g.1, FundamentalDomainFolding.complexPlaceInclusion_mem_adelicLevi w g.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
theorem comp_mem (x : AdelicLeviType E N I) (w : AutomorphicRepresentationsGL.CP E) : x.1.1.2 w ∈ BlockDiagonalSubgroup (N := N) I := (FundamentalDomainFolding.mem_adelicLevi.1 x.2).2.1 w
theorem complexPlaceEmbedding_central (w : AutomorphicRepresentationsGL.CP E) {z : BlockDiagonalSubgroup (N := N) I} (hz : ∀ g : BlockDiagonalSubgroup (N := N) I, g * z = z * g) (x : AdelicLeviType E N I) :
    x * jH w z = jH w z * x := by
  refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) ?_)
  · simp [jH, AutomorphicRepresentationsGL.jC]
  · funext w'
    by_cases e : w' = w
    · subst e
      have := congrArg Subtype.val (hz ⟨_, comp_mem x w'⟩)
      simpa [jH, AutomorphicRepresentationsGL.jC] using this
    · simp [jH, AutomorphicRepresentationsGL.jC, e]
  · simp [jH, AutomorphicRepresentationsGL.jC]
end LeviCovering
open LeviCovering in
theorem unip : LeviHaarRightExpInvariant := by
  intro E _ _ _ N _ _ I μ w Y s h hI hμ hY hM
  have : LocallyCompactSpace (AdelicLeviType E N I) := (FundamentalDomainFolding.isClosed_adelicLevi (E := E) (N := N) (I := I)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  let χ : AdelicLeviType E N I →* ℝ≥0 := Measure.modularCharacter
  have hm : AutomorphicRepresentationsGL.matrixExpGL Y s ∈ BlockDiagonalSubgroup (N := N) I := by
    have := (FundamentalDomainFolding.mem_adelicLevi.1 h).2.1 w
    change isBlockDiagonalFor I (AutomorphicRepresentationsGL.matrixExpGL Y s).val
    simpa [AutomorphicRepresentationsGL.jC] using this
  have h1 : χ (jH w ⟨AutomorphicRepresentationsGL.matrixExpGL Y s, hm⟩) = 1 :=
    psi_exp (χ.comp (jH w)) (fun z hz => SymplecticTransfer.mod_central (complexPlaceEmbedding_central w hz)) hY hM s hm
  exact (SymplecticTransfer.mod_eq_one_iff μ _).1 h1
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open UnitaryLift (stU)
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
structure IsAwayFromPlaceFactor (I : Finset ℕ) (w : AutomorphicRepresentationsGL.CP E) (r : AdelicGeneralLinear E N → ℂ) (R R' : ℝ) (Cr : Set (AdelicGeneralLinear E N)) : Prop where
  cpt : IsCompact Cr
  cont : ContinuousOn r (AdelicLevi₂ E (N := N) I)
  fl : ∀ (y : AdelicGeneralLinear E N) (g : GC N), r (y * AutomorphicRepresentationsGL.jC w g) = r y
  fr : ∀ (y : AdelicGeneralLinear E N) (g : GC N), r (AutomorphicRepresentationsGL.jC w g * y) = r y
  sup : ∀ y ∈ AdelicLevi₂ E (N := N) I, r y ≠ 0 → memExpEntryBall R (y.1.2 w) → y ∈ Cr
  lp : ∀ y ∈ AdelicLevi₂ E (N := N) I, r y ≠ 0 → memExpEntryBall R (y.1.2 w) → lip y ≤ R' ∧ lip y⁻¹ ≤ R'
  kv : ∀ k ∈ LeviMaximalCompact₃ E (N := N) I, ∀ y ∈ AdelicLevi₂ E (N := N) I, r ((thJ k)⁻¹ * y * k) = r y
def IsSupportedInLeviBall (I : Finset ℕ) (R : ℝ) (f : GC N → ℂ) : Prop := ∀ y : GC N, inM I y.val → f y ≠ 0 → memExpEntryBall R y
def Kf (I : Finset ℕ) (w : AutomorphicRepresentationsGL.CP E) (r : AdelicGeneralLinear E N → ℂ) (f : GC N → ℂ) (m : AdelicGeneralLinear E N) : ℂ :=
  leviTwistedKernel I (fun y => f (y.1.2 w) * r y) m
theorem Kf_eq (w : AutomorphicRepresentationsGL.CP E) (r : AdelicGeneralLinear E N → ℂ) (f : GC N → ℂ) (m : AdelicGeneralLinear E N) :
    Kf I w r f m = ∑' p : ↥(RationalLevi E (N := N) I) × ℤ, f ((yy m p).1.2 w) * r (yy m p) := rfl
theorem twistedConjugate_mem (hI : IsThetaStableBreakSet N I) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I) (p : ↥(RationalLevi E (N := N) I) × ℤ) : yy m p ∈ AdelicLevi₂ E (N := N) I :=
  mul_mem (mul_mem (mul_mem (inv_mem (adelicInvolution_mem_adelicLevi hI hm)) (rational_mem_adelicLevi p.1.2)) (twoPowScalar_mem _)) hm
theorem continuous_twistedConjugate (p : ↥(RationalLevi E (N := N) I) × ℤ) : Continuous fun m : AdelicGeneralLinear E N => yy m p := by
  unfold yy
  exact ((continuous_adelicInvolution.inv.mul continuous_const).mul continuous_const).mul continuous_id
theorem continuous_complexPlaceComponent (w : AutomorphicRepresentationsGL.CP E) : Continuous fun y : AdelicGeneralLinear E N => y.1.2 w :=
  (continuous_apply w).comp (continuous_snd.comp continuous_fst)
theorem ball_closed (R : ℝ) : IsClosed {y : GC N | memExpEntryBall R y} := by
  have : {y : GC N | memExpEntryBall R y} = ⋂ a, ⋂ b, {y : GC N | ‖y.val a b‖ ≤ Real.exp R ∧ ‖((y⁻¹ : GC N)).val a b‖ ≤ Real.exp R} := by
    ext y; simp [memExpEntryBall]
  rw [this]
  refine isClosed_iInter fun a => isClosed_iInter fun b => IsClosed.inter ?_ ?_
  · exact isClosed_le (Units.continuous_val.matrix_elem a b).norm continuous_const
  · exact isClosed_le (Units.continuous_coe_inv.matrix_elem a b).norm continuous_const
section main
variable {w : AutomorphicRepresentationsGL.CP E} {r : AdelicGeneralLinear E N → ℂ} {R R' : ℝ} {Cr : Set (AdelicGeneralLinear E N)} (hr : IsAwayFromPlaceFactor I w r R R' Cr) (hI : IsThetaStableBreakSet N I) (h1 : DegreeInvariance) (hN : 1 ≤ N)
include hr hI h1 hN
theorem Kf_term {f : GC N → ℂ} (hf : IsSupportedInLeviBall I R f) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I) (p : ↥(RationalLevi E (N := N) I) × ℤ)
    (h : f ((yy m p).1.2 w) * r (yy m p) ≠ 0) : yy m p ∈ Cr := by
  have hy := twistedConjugate_mem hI hm p
  exact hr.sup _ hy (right_ne_zero_of_mul h) (hf _ ((mem_adelicLevi.1 hy).2.1 w) (left_ne_zero_of_mul h))
theorem Kf_fin {D : Set (AdelicGeneralLinear E N)} (hD : IsCompact D) : ∃ S : Finset (↥(RationalLevi E (N := N) I) × ℤ),
    ∀ m ∈ D, ∀ p, yy m p ∈ Cr → p ∈ S := by
  have := fin_y (I := I) h1 hN hD hr.cpt
  exact ⟨this.toFinset, fun m hm p hp => this.mem_toFinset.2 ⟨m, hm, hp⟩⟩
theorem Kf_sum {f : GC N → ℂ} (hf : IsSupportedInLeviBall I R f) {S : Finset (↥(RationalLevi E (N := N) I) × ℤ)} {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I)
    (hS : ∀ p, yy m p ∈ Cr → p ∈ S) : Kf I w r f m = ∑ p ∈ S, f ((yy m p).1.2 w) * r (yy m p) := by
  rw [Kf_eq]
  refine tsum_eq_sum fun p hp => ?_
  by_contra c
  exact hp (hS p (Kf_term hr hI h1 hN hf hm p c))
theorem Kf_cont {f : GC N → ℂ} (hf : IsSupportedInLeviBall I R f) (hc : Continuous f) : Continuous fun m : AdelicLeviType E N I => Kf I w r f m.1 := by
  have hcl : IsClosed (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)) := isClosed_adelicLevi
  have : LocallyCompactSpace (AdelicLeviType E N I) := hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  rw [continuous_iff_continuousAt]
  intro x0
  obtain ⟨D, hD, hx⟩ := exists_compact_mem_nhds x0
  obtain ⟨S, hS⟩ := Kf_fin hr hI h1 hN (hD.image continuous_subtype_val)
  have ev : ∀ᶠ m : AdelicLeviType E N I in 𝓝 x0, Kf I w r f m.1 = ∑ p ∈ S, f ((yy m.1 p).1.2 w) * r (yy m.1 p) :=
    Filter.mem_of_superset hx fun m hm => Kf_sum hr hI h1 hN hf m.2 (hS _ ⟨m, hm, rfl⟩)
  refine ContinuousAt.congr ?_ (ev.mono fun _ h => h.symm)
  refine Continuous.continuousAt (continuous_finsetSum _ fun p _ => Continuous.mul ?_ ?_)
  · exact hc.comp ((continuous_complexPlaceComponent w).comp ((continuous_twistedConjugate p).comp continuous_subtype_val))
  · exact hr.cont.comp_continuous ((continuous_twistedConjugate p).comp continuous_subtype_val) fun m => twistedConjugate_mem hI m.2 p
end main
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open UnitaryLift (stU)
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
def complexPlaceFlow (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) (s : ℝ) : AdelicGeneralLinear E N := AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)
theorem continuous_complexPlaceInclusion (w : AutomorphicRepresentationsGL.CP E) : Continuous (AutomorphicRepresentationsGL.jC (ι := Fin N) w) := by
  classical
  refine (continuous_const.prodMk (continuous_pi fun w' => ?_)).prodMk continuous_const
  by_cases e : w' = w
  · subst e; simpa [AutomorphicRepresentationsGL.jC] using continuous_id'
  · simpa [AutomorphicRepresentationsGL.jC, e] using continuous_const
theorem continuous_adelicOneParameterFlow (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) : Continuous (complexPlaceFlow (N := N) w Y) := (continuous_complexPlaceInclusion w).comp (continuous_oneParameterExp Y)
theorem aF_mem_MA (w : AutomorphicRepresentationsGL.CP E) {Y : ComplexSquareMatrix N} (hM : inM I Y) (s : ℝ) : complexPlaceFlow w Y s ∈ AdelicLevi₂ E (N := N) I := complexPlaceInclusion_mem_adelicLevi w (blockDiagonal_oneParameterExp hM s)
theorem aF_add_eq_mul (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) (s t : ℝ) : complexPlaceFlow w Y (s + t) = complexPlaceFlow w Y s * complexPlaceFlow w Y t := by
  simp only [complexPlaceFlow, oneParameterExp_add, map_mul]
theorem adelicOneParameterFlow_zero (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) : complexPlaceFlow w Y 0 = 1 := by
  simp only [complexPlaceFlow, oneParameterExp_zero, map_one]
theorem twistedConjugate_flow_at_place (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) (s : ℝ) (m : AdelicGeneralLinear E N) (p : ↥(RationalLevi E (N := N) I) × ℤ) :
    (yy (m * complexPlaceFlow w Y s) p).1.2 w = pth Y ((yy m p).1.2 w) s := by
  classical
  rw [yy_mul_right, complexPlaceFlow, adelicInvolution_complexPlaceInclusion, ← map_inv]
  simp only [pth, localInvolution_eq_revStarInv]
  show (AutomorphicRepresentationsGL.jC w (stU (AutomorphicRepresentationsGL.matrixExpGL Y s))⁻¹).1.2 w * (yy m p).1.2 w * (AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL Y s)).1.2 w = _
  simp [AutomorphicRepresentationsGL.jC]
theorem pth_blk (hI : IsThetaStableBreakSet N I) {Y : ComplexSquareMatrix N} (hM : inM I Y) {y : GC N} (hy : inM I y.val) (s : ℝ) : inM I (pth Y y s).val := by
  have a : isBlockDiagonalFor I (TwistedTraceFormula.thJ (AutomorphicRepresentationsGL.matrixExpGL Y s))⁻¹.val := by
    rw [localInvolution_eq_revStarInv]; exact blockDiagonal_inv₂ (blockDiagonal_revStarInv hI (blockDiagonal_oneParameterExp hM s))
  exact blockDiagonal_mul₄ (blockDiagonal_mul₄ a hy) (blockDiagonal_oneParameterExp hM s)
section main
variable {w : AutomorphicRepresentationsGL.CP E} {r : AdelicGeneralLinear E N → ℂ} {R R' : ℝ} {Cr : Set (AdelicGeneralLinear E N)} (hr : IsAwayFromPlaceFactor I w r R R' Cr) (hI : IsThetaStableBreakSet N I) (h1 : DegreeInvariance) (hN : 1 ≤ N)
theorem r_flow (hr : IsAwayFromPlaceFactor I w r R R' Cr) (Y : ComplexSquareMatrix N) (s : ℝ) (m : AdelicGeneralLinear E N) (p : ↥(RationalLevi E (N := N) I) × ℤ) :
    r (yy (m * complexPlaceFlow w Y s) p) = r (yy m p) := by
  rw [yy_mul_right, complexPlaceFlow, adelicInvolution_complexPlaceInclusion, ← map_inv, hr.fl, hr.fr]
theorem tw_ball {f : GC N → ℂ} (hI : IsThetaStableBreakSet N I) (hs : IsSmoothAlongLevi (N := N) ∅ f) (hf : IsSupportedInLeviBall I R f) (Y : (SymmetricComplexGL N).g) (hM : inM I Y.1) {y : GC N} (hy : inM I y.val)
    (h : twJ Y f y ≠ 0) : memExpEntryBall R y := by
  by_contra hb
  have t : ∀ᶠ s in 𝓝 (0 : ℝ), ¬ memExpEntryBall R (pth Y.1 y s) := by
    have c := (continuous_twistedFlow Y.1 y).continuousAt (x := 0)
    have o : IsOpen {z : GC N | ¬ memExpEntryBall R z} := (ball_closed R).isOpen_compl
    refine c.eventually (o.mem_nhds ?_)
    simpa [pth_zero] using hb
  have z : (fun s => f (pth Y.1 y s)) =ᶠ[𝓝 0] fun _ => 0 := t.mono fun s hs' => by
    by_contra c
    exact hs' (hf _ (pth_blk hI hM hy s) c)
  have := (isSmoothAlongLevi_derivative hs Y y).congr_of_eventuallyEq z.symm
  exact h (this.unique (hasDerivAt_const _ _))
include hr hI h1 hN
theorem Kf_flow {f : GC N → ℂ} (hf : IsSupportedInLeviBall I R f) (Y : ComplexSquareMatrix N) (hM : inM I Y) {S : Finset (↥(RationalLevi E (N := N) I) × ℤ)} {m : AdelicGeneralLinear E N}
    (hm : m ∈ AdelicLevi₂ E (N := N) I) {s : ℝ} (hS : ∀ p, yy (m * complexPlaceFlow w Y s) p ∈ Cr → p ∈ S) :
    Kf I w r f (m * complexPlaceFlow w Y s) = ∑ p ∈ S, f (pth Y ((yy m p).1.2 w) s) * r (yy m p) := by
  rw [Kf_sum hr hI h1 hN hf (mul_mem hm (aF_mem_MA w hM s)) hS]
  exact Finset.sum_congr rfl fun p _ => by rw [twistedConjugate_flow_at_place, r_flow hr]
def DK (I : Finset ℕ) (w : AutomorphicRepresentationsGL.CP E) (r : AdelicGeneralLinear E N → ℂ) (Y : (SymmetricComplexGL N).g) (f : GC N → ℂ) (m : AdelicGeneralLinear E N) : ℂ :=
  ∑' p : ↥(RationalLevi E (N := N) I) × ℤ, twJ Y f ((yy m p).1.2 w) * r (yy m p)
theorem Kf_der {f : GC N → ℂ} (hs : IsSmoothAlongLevi (N := N) ∅ f) (hf : IsSupportedInLeviBall I R f) (Y : (SymmetricComplexGL N).g) (hM : inM I Y.1) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I) :
    HasDerivAt (fun s => Kf I w r f (m * complexPlaceFlow w Y.1 s)) (DK I w r Y f m) 0 := by
  have cD : IsCompact ((fun s => m * complexPlaceFlow w Y.1 s) '' Set.Icc (-1) 1) :=
    isCompact_Icc.image (continuous_const.mul (continuous_adelicOneParameterFlow w Y.1))
  obtain ⟨S, hS⟩ := Kf_fin hr hI h1 hN cD
  have e0 : DK I w r Y f m = ∑ p ∈ S, twJ Y f ((yy m p).1.2 w) * r (yy m p) := by
    refine tsum_eq_sum fun p hp => ?_
    by_contra c
    have hy := twistedConjugate_mem hI hm p
    have b := tw_ball hI hs hf Y hM ((mem_adelicLevi.1 hy).2.1 w) (left_ne_zero_of_mul c)
    refine hp (hS (m * complexPlaceFlow w Y.1 0) ⟨0, by norm_num, rfl⟩ p ?_)
    rw [adelicOneParameterFlow_zero, mul_one]
    exact hr.sup _ hy (right_ne_zero_of_mul c) b
  rw [e0]
  have d : HasDerivAt (fun s => ∑ p ∈ S, f (pth Y.1 ((yy m p).1.2 w) s) * r (yy m p)) (∑ p ∈ S, twJ Y f ((yy m p).1.2 w) * r (yy m p)) 0 :=
    HasDerivAt.fun_sum fun p _ => (isSmoothAlongLevi_derivative hs Y _).mul_const _
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with s hs'
  exact Kf_flow hr hI h1 hN hf Y.1 hM hm (hS _ ⟨s, hs', rfl⟩)
theorem Kf_lip {f : GC N → ℂ} (hs : IsSmoothAlongLevi (N := N) ∅ f) (hf : IsSupportedInLeviBall I R f) (Y : (SymmetricComplexGL N).g) (hM : inM I Y.1) {C0 : Set (AdelicGeneralLinear E N)} (hC : IsCompact C0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ m ∈ C0, m ∈ AdelicLevi₂ E (N := N) I → ∀ s : ℝ, |s| ≤ 1 →
      ‖Kf I w r f (m * complexPlaceFlow w Y.1 s) - Kf I w r f m‖ ≤ L * |s| := by
  have cD : IsCompact ((fun q : AdelicGeneralLinear E N × ℝ => q.1 * complexPlaceFlow w Y.1 q.2) '' (C0 ×ˢ Set.Icc (-1) 1)) :=
    (hC.prod isCompact_Icc).image (continuous_fst.mul ((continuous_adelicOneParameterFlow w Y.1).comp continuous_snd))
  obtain ⟨S, hS⟩ := Kf_fin hr hI h1 hN cD
  have cL : IsCompact (⋃ p ∈ S, (fun m : AdelicGeneralLinear E N => (yy m p).1.2 w) '' C0) :=
    S.isCompact_biUnion fun p _ => hC.image ((continuous_complexPlaceComponent w).comp (continuous_twistedConjugate p))
  obtain ⟨L1, hL1, hl⟩ := flow_lip hs Y cL
  have cM : IsCompact (Cr ∩ (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N))) := hr.cpt.inter_right isClosed_adelicLevi
  obtain ⟨Br, hBr⟩ := cM.exists_bound_of_continuousOn (hr.cont.mono Set.inter_subset_right)
  have Br0 : ∀ y ∈ Cr ∩ (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)), 0 ≤ Br := fun y hy => (norm_nonneg _).trans (hBr y hy)
  refine ⟨S.card * (L1 * max Br 0), by positivity, fun m hmC hm s hs' => ?_⟩
  have hs1 := abs_le.1 hs'
  have e1 := Kf_flow hr hI h1 hN hf Y.1 hM hm (s := s) (hS _ ⟨(m, s), ⟨hmC, hs1⟩, rfl⟩)
  have e2 := Kf_sum hr hI h1 hN hf hm (S := S) (m := m) (fun p hp => hS (m * complexPlaceFlow w Y.1 0)
    ⟨(m, 0), ⟨hmC, by norm_num⟩, rfl⟩ p (by rwa [adelicOneParameterFlow_zero, mul_one]))
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have term : ∀ p ∈ S, ‖f (pth Y.1 ((yy m p).1.2 w) s) * r (yy m p) - f ((yy m p).1.2 w) * r (yy m p)‖ ≤ L1 * max Br 0 * |s| := fun p hp => by
    rw [← sub_mul, norm_mul]
    have hy := twistedConjugate_mem hI hm p
    have a := hl ((yy m p).1.2 w) (Set.mem_biUnion hp ⟨m, hmC, rfl⟩) s hs'
    by_cases z : f (pth Y.1 ((yy m p).1.2 w) s) - f ((yy m p).1.2 w) = 0
    · rw [z, norm_zero, zero_mul]; positivity
    by_cases zr : r (yy m p) = 0
    · rw [zr, norm_zero, mul_zero]; positivity
    have b : ‖r (yy m p)‖ ≤ max Br 0 := by
      by_cases z1 : f ((yy m p).1.2 w) = 0
      · have z2 : f (pth Y.1 ((yy m p).1.2 w) s) ≠ 0 := fun e => z (by rw [e, z1, sub_self])
        have hy' := twistedConjugate_mem hI (mul_mem hm (aF_mem_MA w hM s)) p
        have rr := r_flow hr Y.1 s m p
        have bl : memExpEntryBall R ((yy (m * complexPlaceFlow w Y.1 s) p).1.2 w) := hf _ ((mem_adelicLevi.1 hy').2.1 w) (by rwa [twistedConjugate_flow_at_place])
        have := hr.sup _ hy' (by rwa [rr]) bl
        rw [← rr]
        exact (hBr _ ⟨this, hy'⟩).trans (le_max_left _ _)
      · have bl := hf _ ((mem_adelicLevi.1 hy).2.1 w) z1
        exact (hBr _ ⟨hr.sup _ hy zr bl, hy⟩).trans (le_max_left _ _)
    calc _ ≤ (L1 * |s|) * max Br 0 := mul_le_mul a b (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ p ∈ S, L1 * max Br 0 * |s| := Finset.sum_le_sum term
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
theorem Kf_bd {f : GC N → ℂ} (hf : IsSupportedInLeviBall I R f) (hc : Continuous f) {C0 : Set (AdelicGeneralLinear E N)} (hC : IsCompact C0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ m ∈ C0, m ∈ AdelicLevi₂ E (N := N) I → ‖Kf I w r f m‖ ≤ c := by
  have cM : IsCompact (Subtype.val ⁻¹' C0 : Set (AdelicLeviType E N I)) :=
    (isClosed_adelicLevi (E := E) (N := N) (I := I)).isClosedEmbedding_subtypeVal.isCompact_preimage hC
  obtain ⟨c, hc'⟩ := cM.exists_bound_of_continuousOn (Kf_cont hr hI h1 hN hf hc).continuousOn
  exact ⟨max c 0, le_max_right _ _, fun m hm hmA => (hc' ⟨m, hmA⟩ hm).trans (le_max_left _ _)⟩
end main
theorem Kf_gam (hI : IsThetaStableBreakSet N I) (w : AutomorphicRepresentationsGL.CP E) (r : AdelicGeneralLinear E N → ℂ) (f : GC N → ℂ) {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I) (m : AdelicGeneralLinear E N) :
    Kf I w r f (γ * m) = Kf I w r f m := by
  refine inv_closure (Kf I w r f) ?_ γ hγ m
  rintro s (⟨δ, hδ, rfl⟩ | ⟨z, rfl⟩) m
  · exact ker_rat hI hδ _ _
  · exact ker_sc _ _ _
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory Asymptotics
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open UnitaryLift (stU)
theorem chain0 {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) {u : ℝ → Fin n → ℝ} {L : ℝ}
    (hL : ∀ s : ℝ, |s| ≤ 1 → ‖u s - u 0‖ ≤ L * |s|) {b : Fin n → ℝ}
    (hd : ∀ i, fderiv ℝ G (u 0) (Pi.single i 1) ≠ 0 → HasDerivAt (fun s => u s i) (b i) 0) :
    HasDerivAt (fun s => G (u s)) (∑ i, fderiv ℝ G (u 0) (Pi.single i 1) * b i) 0 := by
  set DG := fderiv ℝ G (u 0) with hDG
  have hf : HasFDerivAt G DG (u 0) := ((hG.differentiable (by simp)) (u 0)).hasFDerivAt
  have ev : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
    simpa [Real.dist_eq] using (Metric.mem_ball.1 hs).le
  have o2 : (fun s => u s - u 0) =O[𝓝 0] fun s : ℝ => s :=
    IsBigO.of_bound L (ev.mono fun s hs => by simpa using hL s hs)
  have ht : Tendsto u (𝓝 0) (𝓝 (u 0)) := by
    have : Tendsto (fun s => u s - u 0) (𝓝 0) (𝓝 0) := o2.trans_tendsto tendsto_id
    simpa using this.add_const (u 0)
  have o1 := hf.isLittleO.comp_tendsto ht
  have o3 := o1.trans_isBigO o2
  have hρ : HasDerivAt (fun s => G (u s) - G (u 0) - DG (u s - u 0)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa [Function.comp_def] using o3
  have hl : HasDerivAt (fun s => ∑ i, DG (Pi.single i 1) * (u s i - u 0 i)) (∑ i, DG (Pi.single i 1) * b i) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    by_cases h : DG (Pi.single i 1) = 0
    · simpa [h] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · exact ((hd i h).sub_const _).const_mul _
  have e : ∀ s, DG (u s - u 0) = ∑ i, DG (Pi.single i 1) * (u s i - u 0 i) := fun s => by
    conv_lhs => rw [pi_eq_sum_univ' (u s - u 0)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have := (hρ.add hl).add_const (G (u 0))
  simp only [zero_add, e] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
def IsInKernelSupport (I : Finset ℕ) (w : AutomorphicRepresentationsGL.CP E) (r : AdelicGeneralLinear E N → ℂ) (R : ℝ) (m : AdelicGeneralLinear E N) : Prop :=
  ∃ p : ↥(RationalLevi E (N := N) I) × ℤ, r (yy m p) ≠ 0 ∧ memExpEntryBall R ((yy m p).1.2 w)
theorem standardIndicator_eq_zero_or_one₂ (h2 : DegreeSupermodularNorthcott) (J : Finset ℕ) (m : AdelicGeneralLinear E N) : standardFlagPolygonIndicator h2 J m = 0 ∨ standardFlagPolygonIndicator h2 J m = 1 := by
  classical
  unfold standardFlagPolygonIndicator
  split_ifs <;> simp
section G
variable {w : AutomorphicRepresentationsGL.CP E} {r : AdelicGeneralLinear E N → ℂ} {R R' : ℝ} {Cr : Set (AdelicGeneralLinear E N)} {h2 : DegreeSupermodularNorthcott} {G : (Fin (N / 2) → ℝ) → ℝ} {T c : ℝ}
theorem sup_gap (hr : IsAwayFromPlaceFactor I w r R R' Cr) (hI : IsThetaStableBreakSet N I) (h1 : DegreeInvariance) (hd : DegreeDuality) (hf : PolygonSymmetryOfKernelSupport) (hR : 0 ≤ R')
    {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I) (hs : IsInKernelSupport I w r R m) {j : ℕ} (j1 : 1 ≤ j) (jN : j < N) :
    (adelicDegreeFunction h2 m).gap j - 4 * R' * j ≤ (adelicDegreeFunction h2 m).gap (N - j) := by
  classical
  obtain ⟨p, a, b⟩ := hs
  have hl : lip ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * m) ≤ R' ∧ lip ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * m)⁻¹ ≤ R' :=
    hr.lp _ (twistedConjugate_mem hI hm p) a b
  have ne : lipschitzBallIndicator (E := E) (N := N) R' ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * m) ≠ 0 := by
    unfold lipschitzBallIndicator; rw [if_pos hl]; exact one_ne_zero
  exact (hf h1 hd E N h2 _ R' m p.1.1 p.2 hR (lipschitzBallIndicator_support R') ne).2.1 j j1 jN
theorem sup_big (hr : IsAwayFromPlaceFactor I w r R R' Cr) (hI : IsThetaStableBreakSet N I) (h1 : DegreeInvariance) (hd : DegreeDuality) (hf : PolygonSymmetryOfKernelSupport) (hR : 0 ≤ R')
    {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I) (hs : IsInKernelSupport I w r R m) {j : ℕ} (j1 : 1 ≤ j) (jN : j < N) {x : ℝ}
    (h : x ≤ (adelicDegreeFunction h2 m).gap j + (adelicDegreeFunction h2 m).gap (N - j)) : x / 2 - 2 * R' * N ≤ (adelicDegreeFunction h2 m).gap j := by
  have a := sup_gap (h2 := h2) hr hI h1 hd hf hR hm hs (j := N - j) (by omega) (by omega)
  rw [show N - (N - j) = j by omega] at a
  have c1 : ((N - j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N j
  have := mul_le_mul_of_nonneg_left c1 hR
  nlinarith
structure CutoffAssumptions (h2 : DegreeSupermodularNorthcott) (I : Finset ℕ) (G : (Fin (N / 2) → ℝ) → ℝ) (T R' c : ℝ) (E : Type) [Field E] [NumberField E] [IsCMField E] : Prop where
  H1 : ∀ m ∈ AdelicLevi₂ E (N := N) I, G (halfPolygonVector h2 m) ≠ 0 → standardFlagPolygonIndicator h2 I m = 1 → ∀ j ∈ I, T ≤ (adelicDegreeFunction h2 m).gap j + (adelicDegreeFunction h2 m).gap (N - j)
  R0 : 0 ≤ R'
  c0 : 0 ≤ c
  hT : 4 * R' * N + 24 * c * N < T
def gg (h2 : DegreeSupermodularNorthcott) (I : Finset ℕ) (G : (Fin (N / 2) → ℝ) → ℝ) (m : AdelicGeneralLinear E N) : ℝ := G (halfPolygonVector h2 m) * standardFlagPolygonIndicator h2 I m
section st
variable (hg : CutoffAssumptions h2 I G T R' c E) (hr : IsAwayFromPlaceFactor I w r R R' Cr) (hI : IsThetaStableBreakSet N I) (h1 : DegreeInvariance) (hd : DegreeDuality) (hf : PolygonSymmetryOfKernelSupport)
include hg hr hI h1 hd hf
theorem std_fwd {x y : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (hs : IsInKernelSupport I w r R x) {c' : ℝ} (c0 : 0 ≤ c') (cc : c' ≤ c) (hc : Cl x y c')
    (a : G (halfPolygonVector h2 x) ≠ 0) (b : standardFlagPolygonIndicator h2 I x = 1) : standardFlagPolygonIndicator h2 I y = 1 := standardIndicator_eq_one_iff.2 fun j hj => by
  obtain ⟨j0, jN⟩ := hI.1 j hj
  have big := sup_big hr hI h1 hd hf hg.R0 hx hs j0 jN (hg.H1 x hx a b j hj)
  have t := hg.hT
  have jc : (j : ℝ) ≤ N := by exact_mod_cast jN.le
  have e1 : c' * j ≤ c * N := mul_le_mul cc jc (by positivity) hg.c0
  have cn := mul_nonneg hg.c0 (Nat.cast_nonneg (α := ℝ) N)
  exact hc.std c0 j0 jN (by nlinarith) (Ch.rk_std jN.le) (standardIndicator_eq_one_iff.1 b j hj)
theorem std_backward {x y : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (hy : y ∈ AdelicLevi₂ E (N := N) I) (hs : IsInKernelSupport I w r R x) {c' : ℝ} (c0 : 0 ≤ c') (cc : c' ≤ c) (hc : Cl x y c')
    (a : G (halfPolygonVector h2 y) ≠ 0) (b : standardFlagPolygonIndicator h2 I y = 1) : standardFlagPolygonIndicator h2 I x = 1 ∧ ∀ j ∈ I, 6 * c * N < (adelicDegreeFunction h2 x).gap j := by
  have t := hg.hT
  have cn := mul_nonneg hg.c0 (Nat.cast_nonneg (α := ℝ) N)
  have key : ∀ j ∈ I, (T - 4 * c * N) / 2 - 2 * R' * N ≤ (adelicDegreeFunction h2 x).gap j := fun j hj => by
    obtain ⟨j0, jN⟩ := hI.1 j hj
    have s1 := hg.H1 y hy a b j hj
    have g1 := hc.symm.gap (h2 := h2) c0 j0 jN
    have g2 := hc.symm.gap (h2 := h2) c0 (k := N - j) (by omega) (by omega)
    have e : ((N - j : ℕ) : ℝ) = N - j := by push_cast [Nat.cast_sub jN.le]; ring
    rw [e] at g2
    have e2 : c' * N ≤ c * N := mul_le_mul_of_nonneg_right cc (Nat.cast_nonneg _)
    exact sup_big hr hI h1 hd hf hg.R0 hx hs j0 jN (by nlinarith)
  refine ⟨standardIndicator_eq_one_iff.2 fun j hj => ?_, fun j hj => by linarith [key j hj]⟩
  obtain ⟨j0, jN⟩ := hI.1 j hj
  have jc : (j : ℝ) ≤ N := by exact_mod_cast jN.le
  have e1 : c' * j ≤ c * N := mul_le_mul cc jc (by positivity) hg.c0
  have g1 := hc.gap (h2 := h2) c0 j0 jN
  have k1 := key j hj
  exact hc.symm.std c0 j0 jN (by nlinarith) (Ch.rk_std jN.le) (standardIndicator_eq_one_iff.1 b j hj)
theorem gg_lipschitz_bound {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ u v, |G u - G v| ≤ K * ‖u - v‖) {x y : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (hy : y ∈ AdelicLevi₂ E (N := N) I)
    (hs : IsInKernelSupport I w r R x) {c' : ℝ} (c0 : 0 ≤ c') (cc : c' ≤ c) (hc : Cl x y c') : |gg h2 I G y - gg h2 I G x| ≤ K * (4 * c' * N) := by
  have hq : ‖halfPolygonVector h2 y - halfPolygonVector h2 x‖ ≤ 4 * c' * N :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by simpa [Real.norm_eq_abs] using hc.abs_halfPolygonVector_sub_le c0 i
  have both : standardFlagPolygonIndicator h2 I x = 1 → standardFlagPolygonIndicator h2 I y = 1 → |gg h2 I G y - gg h2 I G x| ≤ K * (4 * c' * N) := fun a b => by
    simp only [gg, a, b, mul_one]
    exact (hK _ _).trans (mul_le_mul_of_nonneg_left hq hK0)
  by_cases gx : gg h2 I G x = 0
  · by_cases gy : gg h2 I G y = 0
    · rw [gx, gy]; simp; positivity
    · have a : G (halfPolygonVector h2 y) ≠ 0 := left_ne_zero_of_mul gy
      have b : standardFlagPolygonIndicator h2 I y = 1 := (standardIndicator_eq_zero_or_one₂ h2 I y).resolve_left (right_ne_zero_of_mul gy)
      exact both (std_backward hg hr hI h1 hd hf hx hy hs c0 cc hc a b).1 b
  · have a : G (halfPolygonVector h2 x) ≠ 0 := left_ne_zero_of_mul gx
    have b : standardFlagPolygonIndicator h2 I x = 1 := (standardIndicator_eq_zero_or_one₂ h2 I x).resolve_left (right_ne_zero_of_mul gx)
    exact both b (std_fwd hg hr hI h1 hd hf hx hs c0 cc hc a b)
theorem polygonFunction_derivative {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (hs : IsInKernelSupport I w r R x) {Y : ComplexSquareMatrix N} (hM : inM I Y)
    (hcl : ∀ s : ℝ, |s| ≤ 1 → Cl x (x * complexPlaceFlow w Y s) (c * |s|)) {v : ℝ}
    (hv : HasDerivAt (fun s => G (halfPolygonVector h2 (x * complexPlaceFlow w Y s))) v 0)
    (hiso : standardFlagPolygonIndicator h2 I x = 1 → ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, 0 < |(q : ℝ)| ∧ |(q : ℝ)| < ε ∧ standardFlagPolygonIndicator h2 I (x * complexPlaceFlow w Y q) = 1) :
    HasDerivAt (fun s => gg h2 I G (x * complexPlaceFlow w Y s)) (standardFlagPolygonIndicator h2 I x * v) 0 := by
  have ev : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
    simpa [Real.dist_eq] using (Metric.mem_ball.1 hs).le
  have c1 : ∀ s : ℝ, |s| ≤ 1 → c * |s| ≤ c := fun s h => by nlinarith [hg.c0]
  have c0 : ∀ s : ℝ, 0 ≤ c * |s| := fun s => mul_nonneg hg.c0 (abs_nonneg s)
  have my : ∀ s, x * complexPlaceFlow w Y s ∈ AdelicLevi₂ E (N := N) I := fun s => mul_mem hx (aF_mem_MA w hM s)
  have zero_of : (¬ (standardFlagPolygonIndicator h2 I x = 1 ∧ ∀ j ∈ I, 6 * c * N < (adelicDegreeFunction h2 x).gap j)) → ∀ s : ℝ, |s| ≤ 1 → gg h2 I G (x * complexPlaceFlow w Y s) = 0 := fun hn s h => by
    by_contra gy
    have a : G (halfPolygonVector h2 (x * complexPlaceFlow w Y s)) ≠ 0 := left_ne_zero_of_mul gy
    have b : standardFlagPolygonIndicator h2 I (x * complexPlaceFlow w Y s) = 1 := (standardIndicator_eq_zero_or_one₂ h2 I _).resolve_left (right_ne_zero_of_mul gy)
    exact hn (std_backward hg hr hI h1 hd hf hx (my s) hs (c0 s) (c1 s h) (hcl s h) a b)
  by_cases big : standardFlagPolygonIndicator h2 I x = 1 ∧ ∀ j ∈ I, 6 * c * N < (adelicDegreeFunction h2 x).gap j
  · rw [big.1, one_mul]
    refine hv.congr_of_eventuallyEq (ev.mono fun s h => ?_)
    have st : standardFlagPolygonIndicator h2 I (x * complexPlaceFlow w Y s) = 1 := standardIndicator_eq_one_iff.2 fun j hj => by
      obtain ⟨j0, jN⟩ := hI.1 j hj
      have jc : (j : ℝ) ≤ N := by exact_mod_cast jN.le
      have e1 : c * |s| * j ≤ c * N := mul_le_mul (c1 s h) jc (by positivity) hg.c0
      have := big.2 j hj
      exact (hcl s h).std (c0 s) j0 jN (by nlinarith) (Ch.rk_std jN.le) (standardIndicator_eq_one_iff.1 big.1 j hj)
    simp [gg, st]
  · have z : (fun s => gg h2 I G (x * complexPlaceFlow w Y s)) =ᶠ[𝓝 0] fun _ => 0 := ev.mono fun s h => zero_of big s h
    have d0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq z
    suffices e : standardFlagPolygonIndicator h2 I x * v = 0 by rw [e]; exact d0
    rcases standardIndicator_eq_zero_or_one₂ h2 I x with s0 | s1
    · simp [s0]
    by_contra ne
    have vne : v ≠ 0 := right_ne_zero_of_mul ne
    have t := hv.eventually_ne (c := 0) vne
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (t.and (ev.filter_mono nhdsWithin_le_nhds))
    obtain ⟨q, q0, q1, q2⟩ := hiso s1 ε hε
    have mem : (q : ℝ) ∈ Metric.ball (0 : ℝ) ε ∩ {(0 : ℝ)}ᶜ :=
      ⟨Metric.mem_ball.2 (by rw [Real.dist_eq, sub_zero]; exact q1), by simpa using abs_pos.1 q0⟩
    obtain ⟨b1, b2⟩ := hb mem
    have := zero_of big q b2
    simp only [gg, q2, mul_one] at this
    exact b1 this
end st
end G
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
open Classical in
def rs (t : ProductTestFunction₄ E N) (w : AutomorphicRepresentationsGL.CP E) (y : AdelicGeneralLinear E N) : ℂ := (∏ v ∈ Finset.univ.erase w, t.fi v (y.1.2 v)) * t.ff y.2
def LevelDataSplitAwayFromPlace : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (I : Finset ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))),
  1 ≤ N → IsThetaStableBreakSet N I → IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (r : ℕ) (R B : ℝ) (w : AutomorphicRepresentationsGL.CP E) (t : ProductTestFunction₄ E N), 1 ≤ R →
    LeviLevelData I I J R r B {w}ᶜ t → ∃ Cr : Set (AdelicGeneralLinear E N), IsAwayFromPlaceFactor I w (rs t w) R (C₀ * R) Cr ∧
      (∀ (f : GC N → ℂ) (y : AdelicGeneralLinear E N), (t.upd w f).fn y = f (y.1.2 w) * rs t w y) ∧ ∀ y : AdelicGeneralLinear E N, t.fn y = t.fi w (y.1.2 w) * rs t w y
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
theorem countable_subgroup_closure {G : Type} [Group G] {S : Set G} (h : S.Countable) : Countable (Subgroup.closure S) := by
  have hT : (S ∪ S⁻¹).Countable := h.union (by
    have : S⁻¹ = (fun x => x⁻¹) '' S := by ext x; simp
    rw [this]; exact h.image _)
  have : Countable ↥(S ∪ S⁻¹) := hT.to_subtype
  let f : List ↥(S ∪ S⁻¹) → G := fun l => (l.map Subtype.val).prod
  have hc : (Set.range f).Countable := Set.countable_range f
  refine (hc.mono fun x hx => ?_).to_subtype
  have hx' : x ∈ (Subgroup.closure S).toSubmonoid := hx
  rw [Subgroup.closure_toSubmonoid] at hx'
  have hx'' : x ∈ (Submonoid.closure (S ∪ S⁻¹) : Set G) := hx'
  rw [Submonoid.closure_eq_image_prod] at hx''
  obtain ⟨l, hl, rfl⟩ := hx''
  refine ⟨l.attach.map fun a => ⟨a.1, hl a.1 a.2⟩, ?_⟩
  simp only [f, List.map_map]
  congr 1
  simp
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
theorem gam_count : Countable (RationalLeviTwoPowerGroup E (N := N) I) := by
  refine countable_subgroup_closure (Set.Countable.union ?_ (Set.countable_range _))
  exact (Set.to_countable _).image _
def ClampedDifferenceQuotient (h2 : DegreeSupermodularNorthcott) (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) (b : ℝ) (i : Fin (N / 2)) (m : AdelicGeneralLinear E N) : ℝ :=
  max (-b) (min b (limsup (fun n : ℕ => (halfPolygonVector h2 (m * complexPlaceFlow w Y (1 / ((n : ℝ) + 1))) i - halfPolygonVector h2 m i) * ((n : ℝ) + 1)) atTop))
theorem tendsto_one_div_add_one_nhdsNE_zero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => by
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simpa using this.ne'⟩
theorem der_seq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → F} {v : F} (h : HasDerivAt u v 0) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) • (u (1 / ((n : ℝ) + 1)) - u 0)) atTop (𝓝 v) := by
  have := (hasDerivAt_iff_tendsto_slope.1 h).comp tendsto_one_div_add_one_nhdsNE_zero
  refine this.congr fun n => ?_
  simp [slope]
theorem clampedDifferenceQuotient_eq_of_hasDerivAt {h2 : DegreeSupermodularNorthcott} {w : AutomorphicRepresentationsGL.CP E} {Y : ComplexSquareMatrix N} {b : ℝ} {i : Fin (N / 2)} {m : AdelicGeneralLinear E N} {v : ℝ}
    (hb : ∀ s : ℝ, |s| ≤ 1 → |halfPolygonVector h2 (m * complexPlaceFlow w Y s) i - halfPolygonVector h2 m i| ≤ b * |s|)
    (h : HasDerivAt (fun s => halfPolygonVector h2 (m * complexPlaceFlow w Y s) i) v 0) : ClampedDifferenceQuotient h2 w Y b i m = v := by
  have e0 : halfPolygonVector h2 (m * complexPlaceFlow w Y 0) i = halfPolygonVector h2 m i := by rw [adelicOneParameterFlow_zero, mul_one]
  have t := der_seq h
  simp only [e0, smul_eq_mul] at t
  have t' : Tendsto (fun n : ℕ => (halfPolygonVector h2 (m * complexPlaceFlow w Y (1 / ((n : ℝ) + 1))) i - halfPolygonVector h2 m i) * ((n : ℝ) + 1)) atTop (𝓝 v) :=
    t.congr fun n => by ring
  have lb : ∀ n : ℕ, |(halfPolygonVector h2 (m * complexPlaceFlow w Y (1 / ((n : ℝ) + 1))) i - halfPolygonVector h2 m i) * ((n : ℝ) + 1)| ≤ b := fun n => by
    have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have s1 : |1 / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one p]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have := hb _ s1
    rw [abs_mul, abs_of_pos p]
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))] at this
    calc _ ≤ b * (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right this p.le
      _ = b := by field_simp
  have vb : |v| ≤ b := le_of_tendsto t'.abs (Eventually.of_forall lb)
  obtain ⟨v1, v2⟩ := abs_le.1 vb
  unfold ClampedDifferenceQuotient
  rw [t'.limsup_eq, min_eq_right v2, max_eq_right v1]
section pt
variable {w : AutomorphicRepresentationsGL.CP E} {r : AdelicGeneralLinear E N → ℂ} {R R' : ℝ} {Cr : Set (AdelicGeneralLinear E N)} {h2 : DegreeSupermodularNorthcott} {G : (Fin (N / 2) → ℝ) → ℝ} {T c : ℝ}
def Hij (h2 : DegreeSupermodularNorthcott) (I : Finset ℕ) (G : (Fin (N / 2) → ℝ) → ℝ) (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) (b : ℝ) (i : Fin (N / 2)) (m : AdelicGeneralLinear E N) : ℝ :=
  fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) * standardFlagPolygonIndicator h2 I m * ClampedDifferenceQuotient h2 w Y b i m
def Dfl (h2 : DegreeSupermodularNorthcott) (I : Finset ℕ) (G : (Fin (N / 2) → ℝ) → ℝ) (w : AutomorphicRepresentationsGL.CP E) (r : AdelicGeneralLinear E N → ℂ) (Y : (SymmetricComplexGL N).g) (b : ℝ) (f : GC N → ℂ) (m : AdelicGeneralLinear E N) : ℂ :=
  (gg h2 I G m : ℂ) * DK I w r Y f m + ((∑ i, Hij h2 I G w Y.1 b i m : ℝ) : ℂ) * Kf I w r f m
def IsNotIsolatedAlongFlow (h2 : DegreeSupermodularNorthcott) (I : Finset ℕ) (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) (x : AdelicGeneralLinear E N) : Prop :=
  standardFlagPolygonIndicator h2 I x = 1 → ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, 0 < |(q : ℝ)| ∧ |(q : ℝ)| < ε ∧ standardFlagPolygonIndicator h2 I (x * complexPlaceFlow w Y q) = 1
theorem Kf_sup {f : GC N → ℂ} (hI : IsThetaStableBreakSet N I) (hf' : IsSupportedInLeviBall I R f) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I) (h : Kf I w r f m ≠ 0) : IsInKernelSupport I w r R m := by
  by_contra c
  refine h (by
    rw [Kf_eq]
    convert tsum_zero with p
    by_contra t
    have hy := twistedConjugate_mem hI hm p
    exact c ⟨p, right_ne_zero_of_mul t, hf' _ ((mem_adelicLevi.1 hy).2.1 w) (left_ne_zero_of_mul t)⟩)
theorem smoothAlongLevi_sup_property {f : GC N → ℂ} (hI : IsThetaStableBreakSet N I) (hs : IsSmoothAlongLevi (N := N) ∅ f) (hf' : IsSupportedInLeviBall I R f) {Y : (SymmetricComplexGL N).g} (hM : inM I Y.1) {m : AdelicGeneralLinear E N}
    (hm : m ∈ AdelicLevi₂ E (N := N) I) (h : DK I w r Y f m ≠ 0) : IsInKernelSupport I w r R m := by
  by_contra c
  refine h (by
    unfold DK
    convert tsum_zero with p
    by_contra t
    have hy := twistedConjugate_mem hI hm p
    exact c ⟨p, right_ne_zero_of_mul t, tw_ball hI hs hf' Y hM ((mem_adelicLevi.1 hy).2.1 w) (left_ne_zero_of_mul t)⟩)
variable (hg : CutoffAssumptions h2 I G T R' c E) (hr : IsAwayFromPlaceFactor I w r R R' Cr) (hI : IsThetaStableBreakSet N I) (h1 : DegreeInvariance) (hd : DegreeDuality) (hf : PolygonSymmetryOfKernelSupport) (hN : 1 ≤ N)
  (hG : ContDiff ℝ (⊤ : ℕ∞) G)
  (H2 : ∀ m ∈ AdelicLevi₂ E (N := N) I, ∀ i : Fin (N / 2), fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) ≠ 0 →
    T ≤ (adelicDegreeFunction h2 m).gap ((i : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((i : ℕ) + 1)))
  {Y : (SymmetricComplexGL N).g} (hY : Y.1ᴴ = Y.1) (hM : inM I Y.1)
  (hcl : ∀ (x : AdelicGeneralLinear E N) (s : ℝ), Cl x (x * complexPlaceFlow w Y.1 s) (c * |s|))
  {f : GC N → ℂ} (hs : IsSmoothAlongLevi (N := N) ∅ f) (hf' : IsSupportedInLeviBall I R f)
include hg hr hI h1 hd hf H2 in
theorem gaps_pos {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (hS : IsInKernelSupport I w r R x) {i : Fin (N / 2)}
    (h : fderiv ℝ G (halfPolygonVector h2 x) (Pi.single i 1) ≠ 0) : 0 < (adelicDegreeFunction h2 x).gap ((i : ℕ) + 1) ∧ 0 < (adelicDegreeFunction h2 x).gap (N - ((i : ℕ) + 1)) := by
  have hi := i.2
  have t := hg.hT
  have cn := mul_nonneg hg.c0 (Nat.cast_nonneg (α := ℝ) N)
  have s1 := H2 x hx i h
  have a := sup_big hr hI h1 hd hf hg.R0 hx hS (j := (i : ℕ) + 1) (by omega) (by omega) s1
  have b := sup_big hr hI h1 hd hf hg.R0 hx hS (j := N - ((i : ℕ) + 1)) (by omega) (by omega) (x := T) (by
    rw [show N - (N - ((i : ℕ) + 1)) = (i : ℕ) + 1 by omega]; linarith)
  constructor <;> nlinarith
include hg hr hI h1 hd hf H2 hY hcl in
theorem q_der {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (hS : IsInKernelSupport I w r R x) {i : Fin (N / 2)}
    (h : fderiv ℝ G (halfPolygonVector h2 x) (Pi.single i 1) ≠ 0) :
    HasDerivAt (fun s => halfPolygonVector h2 (x * complexPlaceFlow w Y.1 s) i) (ClampedDifferenceQuotient h2 w Y.1 (4 * c * N) i x) 0 := by
  obtain ⟨g1, g2⟩ := gaps_pos hg hr hI h1 hd hf H2 hx hS h
  have d := ((dq h1 h2 E N x w Y.1 i hY g1 g2).1).hasDerivAt
  have e := clampedDifferenceQuotient_eq_of_hasDerivAt (h2 := h2) (w := w) (Y := Y.1) (b := 4 * c * N) (i := i) (m := x) (fun s hs' => by
    have := (hcl x s).abs_halfPolygonVector_sub_le (h2 := h2) (mul_nonneg hg.c0 (abs_nonneg s)) i
    calc _ ≤ _ := this
      _ = _ := by ring) d
  rw [e]
  exact d
include hg hr hI h1 hd hf hN hG H2 hY hM hcl hs hf' in
theorem pt_sup {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (hS : IsInKernelSupport I w r R x) (hn : IsNotIsolatedAlongFlow h2 I w Y.1 x) :
    HasDerivAt (fun s => ((gg h2 I G (x * complexPlaceFlow w Y.1 s) : ℝ) : ℂ) * Kf I w r f (x * complexPlaceFlow w Y.1 s)) (Dfl h2 I G w r Y (4 * c * N) f x) 0 := by
  have u0 : halfPolygonVector h2 (x * complexPlaceFlow w Y.1 0) = halfPolygonVector h2 x := by rw [adelicOneParameterFlow_zero, mul_one]
  have hc := chain0 hG (u := fun s => halfPolygonVector h2 (x * complexPlaceFlow w Y.1 s)) (L := 4 * c * N) (b := fun i => ClampedDifferenceQuotient h2 w Y.1 (4 * c * N) i x) (fun s _ => by
      rw [u0]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg.c0) (Nat.cast_nonneg _)) (abs_nonneg s))).2 fun i => ?_
      have := (hcl x s).abs_halfPolygonVector_sub_le (h2 := h2) (mul_nonneg hg.c0 (abs_nonneg s)) i
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      calc _ ≤ _ := this
        _ = _ := by ring)
    (fun i hi => by
      simp only [u0] at hi
      exact q_der hg hr hI h1 hd hf H2 hY hcl hx hS hi)
  simp only [u0] at hc
  have gd := polygonFunction_derivative hg hr hI h1 hd hf hx hS hM (fun s _ => hcl x s) hc hn
  have kd := Kf_der hr hI h1 hN hs hf' Y hM hx
  have pr := gd.ofReal_comp.mul kd
  have e0 : x * complexPlaceFlow w Y.1 0 = x := by rw [adelicOneParameterFlow_zero, mul_one]
  simp only [e0] at pr
  have eD : Dfl h2 I G w r Y (4 * c * N) f x = ((standardFlagPolygonIndicator h2 I x * ∑ i, fderiv ℝ G (halfPolygonVector h2 x) (Pi.single i 1) * ClampedDifferenceQuotient h2 w Y.1 (4 * c * N) i x : ℝ) : ℂ) *
      Kf I w r f x + (gg h2 I G x : ℂ) * DK I w r Y f x := by
    unfold Dfl Hij
    rw [add_comm]
    congr 3
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eD]
  exact pr
include hr hI h1 hN hs hf' hM in
theorem pt_no {Gm : ℝ} (hGm : ∀ y : AdelicGeneralLinear E N, |gg h2 I G y| ≤ Gm) {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (hS : ¬ IsInKernelSupport I w r R x) :
    HasDerivAt (fun s => ((gg h2 I G (x * complexPlaceFlow w Y.1 s) : ℝ) : ℂ) * Kf I w r f (x * complexPlaceFlow w Y.1 s)) 0 0 := by
  have k0 : Kf I w r f x = 0 := by
    by_contra h; exact hS (Kf_sup hI hf' hx h)
  have d0 : DK I w r Y f x = 0 := by
    by_contra h; exact hS (smoothAlongLevi_sup_property hI hs hf' hM hx h)
  have kd := Kf_der hr hI h1 hN hs hf' Y hM hx
  rw [d0] at kd
  have e0 : x * complexPlaceFlow w Y.1 0 = x := by rw [adelicOneParameterFlow_zero, mul_one]
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at kd ⊢
  simp only [zero_add, e0, k0, sub_zero, mul_zero, smul_zero] at kd ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound Gm (Eventually.of_forall fun s => ?_)) kd
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hGm _) (norm_nonneg _)
end pt
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
abbrev LeviLatticeSubgroup (E : Type) [Field E] [NumberField E] (N : ℕ) (I : Finset ℕ) := (RationalLeviTwoPowerGroup E (N := N) I).subgroupOf (AdelicLevi₂ E I)
theorem gam_le : RationalLeviTwoPowerGroup E (N := N) I ≤ AdelicLevi₂ E I := (Subgroup.closure_le _).2 (by
  rintro s (⟨δ, hδ, rfl⟩ | ⟨z, rfl⟩)
  · exact rational_mem_adelicLevi hδ
  · exact twoPowScalar_mem z)
instance gi_count : Countable (LeviLatticeSubgroup E N I) := by
  have := gam_count (E := E) (N := N) (I := I)
  let f : LeviLatticeSubgroup E N I → RationalLeviTwoPowerGroup E (N := N) I := fun γ => ⟨γ.1.1, γ.2⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x => x.1) h))
  exact hf.countable
theorem gg_of_mem_GamM (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hI : IsThetaStableBreakSet N I) (G : (Fin (N / 2) → ℝ) → ℝ) {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I) (m : AdelicGeneralLinear E N) :
    gg h2 I G (γ * m) = gg h2 I G m := by
  have hj : ∀ j ∈ I, j ≤ N := fun j h => (hI.1 j h).2.le
  refine inv_closure (gg h2 I G) ?_ γ hγ m
  rintro s (⟨δ, hδ, rfl⟩ | ⟨z, rfl⟩) m
  · unfold gg
    have hb : isBlockUpperTriangularFor I δ.val := fun a b e => (mem_rationalLevi.1 hδ) a b (ne_of_gt e)
    rw [qv_ratG_mul h1, standardIndicator_rational_mul h1 hb hj]
  · unfold gg
    rw [qv_sc2_mul, standardIndicator_twoPowScalar_mul z hj]
theorem isSmoothAlongLevi_continuous {f : GC N → ℂ} (h : IsSmoothAlongLevi (N := N) ∅ f) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨F, hF, e⟩ := sm0 h x
  exact (hF.continuous.comp Units.continuous_val).continuousAt.congr (e.mono fun _ h => h.symm)
section fl
variable {w : AutomorphicRepresentationsGL.CP E} {r : AdelicGeneralLinear E N → ℂ} {R R' : ℝ} {Cr : Set (AdelicGeneralLinear E N)} {h2 : DegreeSupermodularNorthcott} {G : (Fin (N / 2) → ℝ) → ℝ} {T c : ℝ}
variable [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem measurable_polygonFunction (h1 : DegreeInvariance) (hI : IsThetaStableBreakSet N I) (hG : Continuous G) : Measurable fun m : AdelicLeviType E N I => gg h2 I G m.1 := by
  have hj : ∀ j ∈ I, j ≤ N := fun j h => (hI.1 j h).2.le
  exact ((hG.measurable.comp (measurable_polygonVector h1 h2)).mul (measurable_standardIndicator h1 h2 hj)).comp measurable_subtype_coe
variable (hg : CutoffAssumptions h2 I G T R' c E) (hr : IsAwayFromPlaceFactor I w r R R' Cr) (hI : IsThetaStableBreakSet N I) (h1 : DegreeInvariance) (hd : DegreeDuality) (hf : PolygonSymmetryOfKernelSupport) (hN : 1 ≤ N)
  (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G)
  (H2 : ∀ m ∈ AdelicLevi₂ E (N := N) I, ∀ i : Fin (N / 2), fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) ≠ 0 →
    T ≤ (adelicDegreeFunction h2 m).gap ((i : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((i : ℕ) + 1)))
  {Y : (SymmetricComplexGL N).g} (hY : Y.1ᴴ = Y.1) (hM : inM I Y.1)
  (hcl : ∀ (x : AdelicGeneralLinear E N) (s : ℝ), Cl x (x * complexPlaceFlow w Y.1 s) (c * |s|))
  {f : GC N → ℂ} (hs : IsSmoothAlongLevi (N := N) ∅ f) (hf' : IsSupportedInLeviBall I R f)
  {μ : Measure (AdelicLeviType E N I)} [μ.IsHaarMeasure] {α : AdelicLeviType E N I → ℝ} (hα : Wt (LeviLatticeSubgroup E N I) α)
  (hu : ∀ s : ℝ, μ.map (· * (⟨complexPlaceFlow w Y.1 s, aF_mem_MA w hM s⟩ : AdelicLeviType E N I)) = μ)
  {Cm : Set (AdelicLeviType E N I)} (hCm : IsCompact Cm) {A : ℝ} (hA : ∀ u ∈ tsupport G, ∀ i, |u i| ≤ A)
  (hsat : ∀ m : AdelicLeviType E N I, IsInKernelSupport I w r R m.1 → (∀ i, |halfPolygonVector h2 m.1 i| ≤ A) → standardFlagPolygonIndicator h2 I m.1 = 1 → ∃ γ ∈ LeviLatticeSubgroup E N I, γ * m ∈ Cm)
include hg hr hI h1 hd hf hN hG hGc H2 hY hcl hs hf' hα hu hCm hA hsat
theorem flow_int : Integrable (fun m : AdelicLeviType E N I => (α m : ℂ) * Dfl h2 I G w r Y (4 * c * N) f m.1) μ ∧
    ∫ m : AdelicLeviType E N I, (α m : ℂ) * Dfl h2 I G w r Y (4 * c * N) f m.1 ∂μ = 0 := by
  classical
  have hcl0 : IsClosed (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)) := isClosed_adelicLevi
  have : LocallyCompactSpace (AdelicLeviType E N I) := hcl0.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hfc := isSmoothAlongLevi_continuous hs
  have cc0 : 0 ≤ c := hg.c0
  obtain ⟨Gm0, hGm0⟩ := hGc.exists_bound_of_continuous hG.continuous
  obtain ⟨K, hK⟩ := hG.lipschitzWith_of_hasCompactSupport hGc (by simp)
  have hKd : ∀ u v, |G u - G v| ≤ (K : ℝ) * ‖u - v‖ := fun u v => by
    simpa [Real.dist_eq, dist_eq_norm] using hK.dist_le_mul u v
  set Gm := max Gm0 0 with hGmd
  have hGm : ∀ y : AdelicGeneralLinear E N, |gg h2 I G y| ≤ Gm := fun y => by
    unfold gg
    rcases standardIndicator_eq_zero_or_one₂ h2 I y with e | e <;> rw [e]
    · simp [hGmd]
    · have := hGm0 (halfPolygonVector h2 y)
      rw [Real.norm_eq_abs] at this
      rw [mul_one]
      exact this.trans (le_max_left _ _)
  have Gm0' : 0 ≤ Gm := le_max_right _ _
  let aM : ℝ → AdelicLeviType E N I := fun s => ⟨complexPlaceFlow w Y.1 s, aF_mem_MA w hM s⟩
  have caM : Continuous aM := (continuous_adelicOneParameterFlow w Y.1).subtype_mk _
  have aAdd : ∀ s t, aM (s + t) = aM s * aM t := fun s t => Subtype.ext (aF_add_eq_mul w Y.1 s t)
  have a0 : aM 0 = 1 := Subtype.ext (adelicOneParameterFlow_zero w Y.1)
  let F : AdelicLeviType E N I → ℂ := fun m => ((gg h2 I G m.1 : ℝ) : ℂ) * Kf I w r f m.1
  have hFm : Measurable F := (Complex.measurable_ofReal.comp (measurable_polygonFunction h1 hI hG.continuous)).mul
    (Kf_cont hr hI h1 hN hf' hfc).measurable
  have hFi : ∀ γ ∈ LeviLatticeSubgroup E N I, ∀ m, F (γ * m) = F m := fun γ hγ m => by
    have hγ' : γ.1 ∈ RationalLeviTwoPowerGroup E (N := N) I := hγ
    show ((gg h2 I G (γ.1 * m.1) : ℝ) : ℂ) * Kf I w r f (γ.1 * m.1) = _
    rw [gg_of_mem_GamM h1 h2 hI G hγ', Kf_gam hI w r f hγ']
  let Cm' : Set (AdelicLeviType E N I) := (fun q : AdelicLeviType E N I × ℝ => q.1 * aM q.2) '' (Cm ×ˢ Set.Icc (-1) 1)
  have cm' : IsCompact Cm' := (hCm.prod isCompact_Icc).image (continuous_fst.mul (caM.comp continuous_snd))
  have sub' : Cm ⊆ Cm' := fun m hm => ⟨(m, 0), ⟨hm, by norm_num⟩, by simp [a0]⟩
  have cH : IsCompact (Subtype.val '' Cm') := cm'.image continuous_subtype_val
  obtain ⟨L, L0, hL⟩ := Kf_lip hr hI h1 hN hs hf' Y hM cH
  obtain ⟨cΦ, c0, hcΦ⟩ := Kf_bd hr hI h1 hN hf' hfc cH
  set B0 := Gm * L + (K : ℝ) * (4 * c * N) * cΦ + Gm * cΦ with hB0
  have cn := mul_nonneg hg.c0 (Nat.cast_nonneg (α := ℝ) N)
  have B00 : 0 ≤ B0 := by positivity
  let Bs : Set (AdelicLeviType E N I) := {m | ∃ γ ∈ LeviLatticeSubgroup E N I, γ * m ∈ Cm'}
  have mBs : MeasurableSet Bs := by
    have : Bs = ⋃ γ : LeviLatticeSubgroup E N I, (fun m => γ.1 * m) ⁻¹' Cm' := by
      ext m; simp [Bs]
    rw [this]
    exact MeasurableSet.iUnion fun γ => (measurable_const_mul _) cm'.measurableSet
  have of_nz : ∀ m : AdelicLeviType E N I, F m ≠ 0 → ∃ γ ∈ LeviLatticeSubgroup E N I, γ * m ∈ Cm := fun m h => by
    have g0 : gg h2 I G m.1 ≠ 0 := fun e => h (by simp [F, e])
    have k0 : Kf I w r f m.1 ≠ 0 := right_ne_zero_of_mul h
    have a : G (halfPolygonVector h2 m.1) ≠ 0 := left_ne_zero_of_mul g0
    have b : standardFlagPolygonIndicator h2 I m.1 = 1 := (standardIndicator_eq_zero_or_one₂ h2 I _).resolve_left (right_ne_zero_of_mul g0)
    exact hsat m (Kf_sup hI hf' m.2 k0) (fun i => hA _ (subset_tsupport _ a) i) b
  have hF0 : ∀ (m : AdelicLeviType E N I) (s : ℝ), |s| ≤ 1 → F (m * aM s) ≠ 0 → m ∈ Bs := fun m s hs' h => by
    obtain ⟨γ, hγ, hin⟩ := of_nz _ h
    refine ⟨γ, hγ, ⟨(γ * (m * aM s), -s), ⟨hin, ?_⟩, ?_⟩⟩
    · have := abs_le.1 hs'
      constructor <;> simp <;> linarith
    · show γ * (m * aM s) * aM (-s) = γ * m
      rw [mul_assoc, mul_assoc, ← aAdd]; simp [a0]
  have hb : ∀ m ∈ Bs, ∀ s : ℝ, |s| ≤ 1 → ‖F (m * aM s) - F m‖ ≤ B0 * |s| := fun m hm s hs' => by
    obtain ⟨γ, hγ, hin⟩ := hm
    rw [← hFi γ hγ (m * aM s), ← hFi γ hγ m, ← mul_assoc]
    obtain ⟨x, hx⟩ : ∃ x, x = γ * m := ⟨_, rfl⟩
    rw [← hx] at hin ⊢
    have hxH : x.1 ∈ Subtype.val '' Cm' := ⟨x, hin, rfl⟩
    have l1 := hL x.1 hxH x.2 s hs'
    have b1 := hcΦ x.1 hxH x.2
    have cs : c * |s| ≤ c := by nlinarith [hg.c0]
    have e : F (x * aM s) - F x = ((gg h2 I G (x.1 * complexPlaceFlow w Y.1 s) : ℝ) : ℂ) * (Kf I w r f (x.1 * complexPlaceFlow w Y.1 s) - Kf I w r f x.1) +
        (((gg h2 I G (x.1 * complexPlaceFlow w Y.1 s) - gg h2 I G x.1 : ℝ)) : ℂ) * Kf I w r f x.1 := by
      show ((gg h2 I G (x.1 * complexPlaceFlow w Y.1 s) : ℝ) : ℂ) * Kf I w r f (x.1 * complexPlaceFlow w Y.1 s) - ((gg h2 I G x.1 : ℝ) : ℂ) * Kf I w r f x.1 = _
      push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have t1 : |gg h2 I G (x.1 * complexPlaceFlow w Y.1 s)| * ‖Kf I w r f (x.1 * complexPlaceFlow w Y.1 s) - Kf I w r f x.1‖ ≤ Gm * (L * |s|) :=
      mul_le_mul (hGm _) l1 (norm_nonneg _) Gm0'
    have t2 : |gg h2 I G (x.1 * complexPlaceFlow w Y.1 s) - gg h2 I G x.1| * ‖Kf I w r f x.1‖ ≤ (K : ℝ) * (4 * (c * |s|) * N) * cΦ := by
      by_cases z : Kf I w r f x.1 = 0
      · rw [z, norm_zero, mul_zero]; positivity
      exact mul_le_mul (gg_lipschitz_bound hg hr hI h1 hd hf K.2 hKd x.2 (mul_mem x.2 (aF_mem_MA w hM s)) (Kf_sup hI hf' x.2 z)
        (mul_nonneg hg.c0 (abs_nonneg s)) cs (hcl x.1 s)) b1 (norm_nonneg _) (by positivity)
    have t3 : 0 ≤ Gm * cΦ * |s| := by positivity
    calc _ ≤ Gm * (L * |s|) + (K : ℝ) * (4 * (c * |s|) * N) * cΦ := add_le_add t1 t2
      _ ≤ _ := by rw [hB0]; nlinarith
  let Bf : AdelicLeviType E N I → ℝ := Bs.indicator fun _ => B0
  have mB : Measurable Bf := measurable_const.indicator mBs
  have Bf0 : ∀ m, 0 ≤ Bf m := fun m => Set.indicator_nonneg (fun _ _ => B00) m
  have hbd : ∀ m, |Bf m| ≤ B0 := fun m => by
    rw [abs_of_nonneg (Bf0 m)]
    exact Set.indicator_le_self' (fun _ _ => B00) m
  have hsB : ∀ m, Bf m ≠ 0 → ∃ γ ∈ LeviLatticeSubgroup E N I, γ * m ∈ Cm' := fun m h => by
    by_contra c'
    exact h (Set.indicator_of_notMem (s := Bs) c' _)
  have int := int_sat (μ := μ) hα cm'.measurableSet cm'.measure_lt_top.ne mB hbd hsB
  have Fb : ∀ m, ‖F m‖ ≤ Bf m := fun m => by
    by_cases z : F m = 0
    · rw [z, norm_zero]; exact Bf0 m
    obtain ⟨γ, hγ, hin⟩ := of_nz m z
    have mem : m ∈ Bs := ⟨γ, hγ, sub' hin⟩
    show _ ≤ Bs.indicator _ m
    rw [Set.indicator_of_mem mem, ← hFi γ hγ m]
    have b1 := hcΦ (γ * m).1 ⟨γ * m, sub' hin, rfl⟩ (γ * m).2
    show ‖((gg h2 I G (γ * m).1 : ℝ) : ℂ) * Kf I w r f (γ * m).1‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul (hGm (γ * m).1) b1 (norm_nonneg _) Gm0'
    have p1 : 0 ≤ Gm * L := by positivity
    have p2 : 0 ≤ (K : ℝ) * (4 * c * N) * cΦ := by positivity
    rw [hB0]; linarith
  have hI0 : Integrable (fun m => (α m : ℂ) * F m) μ := by
    refine int.mono' ((Complex.measurable_ofReal.comp hα.1).mul hFm).aestronglyMeasurable (.of_forall fun m => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα.2.1 m)]
    exact mul_le_mul_of_nonneg_left (Fb m) (hα.2.1 m)
  let sq : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have sq0 : ∀ n, 0 < sq n := fun n => by positivity
  have sq1 : ∀ n, |sq n| ≤ 1 := fun n => by
    rw [abs_of_pos (sq0 n)]
    exact (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hdom : ∀ n m, ‖(F (m * aM (sq n)) - F m) / (sq n : ℂ)‖ ≤ Bf m := fun n m => by
    by_cases mem : m ∈ Bs
    · show _ ≤ Bs.indicator _ m
      rw [Set.indicator_of_mem mem, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq0 n).le, div_le_iff₀ (sq0 n)]
      have := hb m mem _ (sq1 n)
      rwa [abs_of_pos (sq0 n)] at this
    · have z1 : F m = 0 := by
        by_contra h
        have := hF0 m 0 (by simp) (by simpa [a0] using h)
        exact mem this
      have z2 : F (m * aM (sq n)) = 0 := by
        by_contra h
        exact mem (hF0 m _ (sq1 n) h)
      rw [z1, z2]; simpa using Bf0 m
  let S : Set (AdelicLeviType E N I) := {m | standardFlagPolygonIndicator h2 I m.1 = 1}
  have hj : ∀ j ∈ I, j ≤ N := fun j h => (hI.1 j h).2.le
  have mS : MeasurableSet S := ((measurable_standardIndicator h1 h2 hj).comp measurable_subtype_coe) (measurableSet_singleton 1)
  let aq : ℚ → AdelicLeviType E N I := fun q => aM q
  have ha : ∀ s t, aq (s + t) = aq s * aq t := fun s t => by
    show aM _ = _
    push_cast
    exact aAdd _ _
  let C2 : Set (AdelicLeviType E N I) := (fun q : AdelicLeviType E N I × ℝ => q.1 * aM q.2) '' (Cm' ×ˢ Set.Icc 0 1)
  have c2 : IsCompact C2 := (cm'.prod isCompact_Icc).image (continuous_fst.mul (caM.comp continuous_snd))
  have null : ∀ (γ : LeviLatticeSubgroup E N I) (ε : {q : ℚ // 0 < q}), μ (((fun m => γ.1 * m) ⁻¹' Cm') ∩
      {m | m ∈ S ∧ ∀ q : ℚ, 0 < |q| → |q| < ε.1 → m * aq q ∉ S}) = 0 := fun γ ε => by
    have γ' : (γ.1 : AdelicLeviType E N I) = γ.1 := rfl
    refine iso_null aq ha (fun q => hu q) mS ((measurable_const_mul _) cm'.measurableSet)
      (C' := (fun m => γ.1 * m) ⁻¹' C2) ((((Homeomorph.mulLeft γ.1).isCompact_preimage).2 c2).measure_lt_top.ne) ?_ ε.1 ε.2
    intro s s0 s1 m hm
    refine ⟨(γ.1 * m, (s : ℝ)), ⟨hm, ?_⟩, ?_⟩
    · constructor
      · show (0 : ℝ) ≤ (s : ℝ)
        exact_mod_cast s0
      · show (s : ℝ) ≤ 1
        exact_mod_cast s1
    · exact mul_assoc _ _ _
  have ae : ∀ᵐ m ∂μ, ∀ (γ : LeviLatticeSubgroup E N I) (ε : {q : ℚ // 0 < q}), m ∉ ((fun m => γ.1 * m) ⁻¹' Cm') ∩
      {m | m ∈ S ∧ ∀ q : ℚ, 0 < |q| → |q| < ε.1 → m * aq q ∉ S} :=
    ae_all_iff.2 fun γ => ae_all_iff.2 fun ε => measure_eq_zero_iff_ae_notMem.1 (null γ ε)
  have hlim : ∀ᵐ m ∂μ, Tendsto (fun n => (F (m * aM (sq n)) - F m) / (sq n : ℂ)) atTop (𝓝 (Dfl h2 I G w r Y (4 * c * N) f m.1)) := by
    filter_upwards [ae] with m hm
    let u : ℝ → ℂ := fun s => ((gg h2 I G (m.1 * complexPlaceFlow w Y.1 s) : ℝ) : ℂ) * Kf I w r f (m.1 * complexPlaceFlow w Y.1 s)
    have u0 : u 0 = F m := by
      show ((gg h2 I G (m.1 * complexPlaceFlow w Y.1 0) : ℝ) : ℂ) * Kf I w r f (m.1 * complexPlaceFlow w Y.1 0) = _
      rw [adelicOneParameterFlow_zero, mul_one]
    have conv : ∀ D, HasDerivAt u D 0 → Tendsto (fun n => (F (m * aM (sq n)) - F m) / (sq n : ℂ)) atTop (𝓝 D) := fun D h => by
      refine (der_seq h).congr fun n => ?_
      rw [u0]
      show ((n : ℝ) + 1) • (F (m * aM (sq n)) - F m) = _
      simp only [sq]
      rw [Complex.real_smul]
      push_cast
      field_simp
    have k00 : ¬ IsInKernelSupport I w r R m.1 → Dfl h2 I G w r Y (4 * c * N) f m.1 = 0 := fun h => by
      have k0 : Kf I w r f m.1 = 0 := by
        by_contra z; exact h (Kf_sup hI hf' m.2 z)
      have d0 : DK I w r Y f m.1 = 0 := by
        by_contra z; exact h (smoothAlongLevi_sup_property hI hs hf' hM m.2 z)
      simp [Dfl, k0, d0]
    by_cases mem : m ∈ Bs
    · by_cases hS : IsInKernelSupport I w r R m.1
      · refine conv _ (pt_sup hg hr hI h1 hd hf hN hG H2 hY hM hcl hs hf' m.2 hS fun st ε hε => ?_)
        obtain ⟨γ, hγ, hin⟩ := mem
        obtain ⟨ε', e0, e1⟩ := exists_rat_btwn hε
        have h0 := hm ⟨γ, hγ⟩ ⟨ε', by exact_mod_cast e0⟩
        have h3 : ¬ (m ∈ S ∧ ∀ q : ℚ, 0 < |q| → |q| < ε' → m * aq q ∉ S) := fun h => h0 ⟨hin, h⟩
        push Not at h3
        obtain ⟨q, q0, q1, q2⟩ := h3 st
        refine ⟨q, by exact_mod_cast q0, lt_trans (by exact_mod_cast q1) e1, q2⟩
      · rw [k00 hS]
        exact conv 0 (pt_no hr hI h1 hN hM hs hf' hGm m.2 hS)
    · have z1 : F m = 0 := by
        by_contra h
        exact mem (hF0 m 0 (by simp) (by simpa [a0] using h))
      have z2 : ∀ n, F (m * aM (sq n)) = 0 := fun n => by
        by_contra h
        exact mem (hF0 m _ (sq1 n) h)
      have notsat : IsInKernelSupport I w r R m.1 → (∀ i, |halfPolygonVector h2 m.1 i| ≤ A) → standardFlagPolygonIndicator h2 I m.1 = 1 → False := fun a b c' => by
        obtain ⟨γ, hγ, hin⟩ := hsat m a b c'
        exact mem ⟨γ, hγ, sub' hin⟩
      have D0 : Dfl h2 I G w r Y (4 * c * N) f m.1 = 0 := by
        by_cases hS : IsInKernelSupport I w r R m.1
        · have t1 : (gg h2 I G m.1 : ℂ) * DK I w r Y f m.1 = 0 := by
            by_cases z : gg h2 I G m.1 = 0
            · simp [z]
            · exact (notsat hS (fun i => hA _ (subset_tsupport _ (left_ne_zero_of_mul z)) i)
                ((standardIndicator_eq_zero_or_one₂ h2 I _).resolve_left (right_ne_zero_of_mul z))).elim
          have t2 : ∑ i, Hij h2 I G w Y.1 (4 * c * N) i m.1 = 0 := Finset.sum_eq_zero fun i _ => by
            by_contra z
            have z1' : fderiv ℝ G (halfPolygonVector h2 m.1) (Pi.single i 1) * standardFlagPolygonIndicator h2 I m.1 ≠ 0 := left_ne_zero_of_mul z
            have d1 : fderiv ℝ G (halfPolygonVector h2 m.1) ≠ 0 := fun e => (left_ne_zero_of_mul z1') (by simp [e])
            have d2 : halfPolygonVector h2 m.1 ∈ tsupport G := support_fderiv_subset ℝ d1
            exact notsat hS (hA _ d2) ((standardIndicator_eq_zero_or_one₂ h2 I _).resolve_left (right_ne_zero_of_mul z1'))
          simp [Dfl, t1, t2]
        · exact k00 hS
      rw [D0]
      simp only [z1, z2, sub_zero, zero_div]
      exact tendsto_const_nhds
  exact lim_zero (Γ := LeviLatticeSubgroup E N I) hα hFm hFi hI0 (fun n => aM (sq n)) (fun n => hu _) sq int hdom hlim
end fl
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
def IndexedDerivativeTerm (h2 : DegreeSupermodularNorthcott) (I : Finset ℕ) (G : (Fin (N / 2) → ℝ) → ℝ) (w : AutomorphicRepresentationsGL.CP E) (r : AdelicGeneralLinear E N → ℂ) (ψ : GC N → ComplexSquareMatrix N) (b : ℝ) (i : Fin (N / 2)) (m : AdelicGeneralLinear E N) : ℂ :=
  ∑ j, ((Hij h2 I G w (LeviHermitianBasisMatrix I j) b i m : ℝ) : ℂ) * Kf I w r (fA ψ (LeviHermitianBasisMatrix I j)) m
theorem Dfl_sum (h2 : DegreeSupermodularNorthcott) (G : (Fin (N / 2) → ℝ) → ℝ) (w : AutomorphicRepresentationsGL.CP E) (r : AdelicGeneralLinear E N → ℂ) (ψ : GC N → ComplexSquareMatrix N) (b : ℝ) (m : AdelicGeneralLinear E N) :
    ∑ j, Dfl h2 I G w r (LeviHermitianBasisLie I j) b (fA ψ (LeviHermitianBasisMatrix I j)) m =
      (gg h2 I G m : ℂ) * (∑ j, DK I w r (LeviHermitianBasisLie I j) (fA ψ (LeviHermitianBasisMatrix I j)) m) + ∑ i, IndexedDerivativeTerm h2 I G w r ψ b i m := by
  unfold Dfl IndexedDerivativeTerm
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm (f := fun i j => ((Hij h2 I G w (LeviHermitianBasisMatrix I j) b i m : ℝ) : ℂ) * Kf I w r (fA ψ (LeviHermitianBasisMatrix I j)) m)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_sum, Finset.sum_mul]
  rfl
theorem qv_of_mem_GamM (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I) (m : AdelicGeneralLinear E N) : halfPolygonVector h2 (γ * m) = halfPolygonVector h2 m := by
  refine inv_closure (halfPolygonVector h2) ?_ γ hγ m
  rintro s (⟨δ, hδ, rfl⟩ | ⟨z, rfl⟩) m
  · exact qv_ratG_mul h1 _ _
  · exact qv_sc2_mul _ _
theorem stdI_gam (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hI : IsThetaStableBreakSet N I) {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I) (m : AdelicGeneralLinear E N) : standardFlagPolygonIndicator h2 I (γ * m) = standardFlagPolygonIndicator h2 I m := by
  have hj : ∀ j ∈ I, j ≤ N := fun j h => (hI.1 j h).2.le
  refine inv_closure (standardFlagPolygonIndicator h2 I) ?_ γ hγ m
  rintro s (⟨δ, hδ, rfl⟩ | ⟨z, rfl⟩) m
  · exact standardIndicator_rational_mul h1 (fun a b e => (mem_rationalLevi.1 hδ) a b (ne_of_gt e)) hj _
  · exact standardIndicator_twoPowScalar_mul z hj _
theorem Bq_of_mem_GamM (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) (b : ℝ) (i : Fin (N / 2)) {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I) (m : AdelicGeneralLinear E N) :
    ClampedDifferenceQuotient h2 w Y b i (γ * m) = ClampedDifferenceQuotient h2 w Y b i m := by
  unfold ClampedDifferenceQuotient
  simp only [mul_assoc, qv_of_mem_GamM h1 h2 hγ]
theorem Hij_gam (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hI : IsThetaStableBreakSet N I) (G : (Fin (N / 2) → ℝ) → ℝ) (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) (b : ℝ) (i : Fin (N / 2)) {γ : AdelicGeneralLinear E N}
    (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I) (m : AdelicGeneralLinear E N) : Hij h2 I G w Y b i (γ * m) = Hij h2 I G w Y b i m := by
  unfold Hij
  rw [qv_of_mem_GamM h1 h2 hγ, stdI_gam h1 h2 hI hγ, Bq_of_mem_GamM h1 h2 w Y b i hγ]
theorem Hi_gam (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hI : IsThetaStableBreakSet N I) (G : (Fin (N / 2) → ℝ) → ℝ) (w : AutomorphicRepresentationsGL.CP E) (r : AdelicGeneralLinear E N → ℂ) (ψ : GC N → ComplexSquareMatrix N) (b : ℝ) (i : Fin (N / 2)) {γ : AdelicGeneralLinear E N}
    (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I) (m : AdelicGeneralLinear E N) : IndexedDerivativeTerm h2 I G w r ψ b i (γ * m) = IndexedDerivativeTerm h2 I G w r ψ b i m := by
  unfold IndexedDerivativeTerm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Hij_gam h1 h2 hI G w _ b i hγ, Kf_gam hI w r _ hγ]
theorem abs_Bq_le {h2 : DegreeSupermodularNorthcott} {w : AutomorphicRepresentationsGL.CP E} {Y : ComplexSquareMatrix N} {b : ℝ} (hb : 0 ≤ b) (i : Fin (N / 2)) (m : AdelicGeneralLinear E N) : |ClampedDifferenceQuotient h2 w Y b i m| ≤ b := by
  unfold ClampedDifferenceQuotient
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
section ms
variable [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem measurable_clampedDifferenceQuotient (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) (b : ℝ) (i : Fin (N / 2)) : Measurable (ClampedDifferenceQuotient h2 w Y b i : AdelicGeneralLinear E N → ℝ) := by
  unfold ClampedDifferenceQuotient
  refine measurable_const.max (measurable_const.min (Measurable.limsup fun n => ?_))
  have q := measurable_polygonVector (E := E) (N := N) h1 h2
  have a : Measurable fun m : AdelicGeneralLinear E N => halfPolygonVector h2 m i := (measurable_pi_apply i).comp q
  exact ((a.comp (measurable_mul_const _)).sub a).mul_const _
theorem meas_Hij (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hI : IsThetaStableBreakSet N I) {G : (Fin (N / 2) → ℝ) → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (w : AutomorphicRepresentationsGL.CP E) (Y : ComplexSquareMatrix N) (b : ℝ) (i : Fin (N / 2)) :
    Measurable (Hij h2 I G w Y b i : AdelicGeneralLinear E N → ℝ) := by
  have hj : ∀ j ∈ I, j ≤ N := fun j h => (hI.1 j h).2.le
  unfold Hij
  have c : Continuous fun u => fderiv ℝ G u (Pi.single i 1) := (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((c.measurable.comp (measurable_polygonVector h1 h2)).mul (measurable_standardIndicator h1 h2 hj)).mul (measurable_clampedDifferenceQuotient h1 h2 w Y b i)
end ms
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
def lqLinearMap (N j : ℕ) : ComplexSquareMatrix N →ₗ[ℂ] ℂ where
  toFun := lq j
  map_add' A B := by
    have e : ∀ (n : ℕ), (∑ a : Fin N, if (a : ℕ) < n then (A + B) a a else 0) =
        (∑ a : Fin N, if (a : ℕ) < n then A a a else 0) + ∑ a : Fin N, if (a : ℕ) < n then B a a else 0 := fun n => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    simp only [lq, e, trace_add]
    ring
  map_smul' c A := by
    have e : ∀ (n : ℕ), (∑ a : Fin N, if (a : ℕ) < n then (c • A) a a else 0) = c * ∑ a : Fin N, if (a : ℕ) < n then A a a else 0 := fun n => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    simp only [lq, e, trace_smul, RingHom.id_apply, smul_eq_mul]
    ring
theorem lqLinearMap_apply (j : ℕ) (A : ComplexSquareMatrix N) : lqLinearMap N j A = lq j A := rfl
theorem lq_real (j : ℕ) {Z : ComplexSquareMatrix N} (hZ : Zᴴ = Z) : (((lq j Z).re : ℝ) : ℂ) = lq j Z := by
  have dg : ∀ a, (Z a a).im = 0 := fun a => by
    have := congrFun (congrFun hZ a) a
    have h2 := congrArg Complex.im this
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at h2
    linarith
  have e : ∀ n : ℕ, (∑ a : Fin N, if (a : ℕ) < n then Z a a else 0).im = 0 := fun n => by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs
    · exact dg a
    · simp
  have t : Z.trace.im = 0 := by
    rw [trace, Complex.im_sum]
    exact Finset.sum_eq_zero fun a _ => dg a
  apply Complex.ext
  · simp
  · simp [lq, e, t]
theorem blk_sub {R : Type} [Zero R] {J I' : Finset ℕ} (h : J ⊆ I') {x : Matrix (Fin N) (Fin N) R} (hx : isBlockUpperTriangularFor I' x) : isBlockUpperTriangularFor J x := fun a b e => by
  obtain ⟨j, hj, h1, h2⟩ := exists_break e
  exact hx a b (bk_lt_bk_of_mem (h hj) h1 h2)
theorem comp_conj {x k : AdelicGeneralLinear E N} (w : AutomorphicRepresentationsGL.CP E) : ((thJ k)⁻¹ * x * k).1.2 w = (TwistedTraceFormula.thJ (k.1.2 w))⁻¹ * x.1.2 w * k.1.2 w := by
  rw [adelicInvolution_eq_revStarInv, localInvolution_eq_revStarInv]
  rfl
section pt
variable {w : AutomorphicRepresentationsGL.CP E} {r : AdelicGeneralLinear E N → ℂ} {R R' : ℝ} {Cr : Set (AdelicGeneralLinear E N)} {h2 : DegreeSupermodularNorthcott} {G : (Fin (N / 2) → ℝ) → ℝ} {T c : ℝ}
  {ψ : GC N → ComplexSquareMatrix N} {rr : ℕ} {Bd : ℝ}
theorem BS_fA_of_fldM (hF : IsLeviAdmissibleField I ψ R rr Bd) (A : ComplexSquareMatrix N) : IsSupportedInLeviBall I R (fA ψ A) := fun y hy h =>
  hF.supp y hy fun e => h (by simp [fA, e])
theorem Hi_sup (hI : IsThetaStableBreakSet N I) (hF : IsLeviAdmissibleField I ψ R rr Bd) {b : ℝ} {i : Fin (N / 2)} {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I)
    (h : IndexedDerivativeTerm h2 I G w r ψ b i m ≠ 0) : IsInKernelSupport I w r R m ∧ fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) ≠ 0 ∧ standardFlagPolygonIndicator h2 I m = 1 := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have a : ((Hij h2 I G w (LeviHermitianBasisMatrix I j) b i m : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul hj
  have a' : Hij h2 I G w (LeviHermitianBasisMatrix I j) b i m ≠ 0 := fun e => a (by simp [e])
  have b1 : fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) * standardFlagPolygonIndicator h2 I m ≠ 0 := left_ne_zero_of_mul a'
  exact ⟨Kf_sup hI (BS_fA_of_fldM hF _) hm (right_ne_zero_of_mul hj), left_ne_zero_of_mul b1,
    (standardIndicator_eq_zero_or_one₂ h2 I m).resolve_left (right_ne_zero_of_mul b1)⟩
variable (hg : CutoffAssumptions h2 I G T R' c E) (hr : IsAwayFromPlaceFactor I w r R R' Cr) (hI : IsThetaStableBreakSet N I) (h1 : DegreeInvariance) (hd : DegreeDuality) (hf : PolygonSymmetryOfKernelSupport) (hN : 1 ≤ N)
  (H2 : ∀ m ∈ AdelicLevi₂ E (N := N) I, ∀ i : Fin (N / 2), fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) ≠ 0 →
    T ≤ (adelicDegreeFunction h2 m).gap ((i : ℕ) + 1) + (adelicDegreeFunction h2 m).gap (N - ((i : ℕ) + 1)))
  (hF : IsLeviAdmissibleField I ψ R rr Bd)
  (hcl : ∀ j (x : AdelicGeneralLinear E N) (s : ℝ), Cl x (x * complexPlaceFlow w (LeviHermitianBasisMatrix I j) s) (c * |s|))
include hg hr hI h1 hd hf H2 hcl in
theorem clampedDifferenceQuotient_lq {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (hS : IsInKernelSupport I w r R x) {i : Fin (N / 2)}
    (h : fderiv ℝ G (halfPolygonVector h2 x) (Pi.single i 1) ≠ 0) (j) {b k : GC N} (hb : isBlockUpperTriangularFor {(i : ℕ) + 1, N - ((i : ℕ) + 1)} b.val)
    (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) (e : x.1.2 w = b * k) (d1 : deg x (standardFlagSubspace E N ((i : ℕ) + 1)) = (adelicDegreeFunction h2 x).p ((i : ℕ) + 1))
    (d2 : deg x (standardFlagSubspace E N (N - ((i : ℕ) + 1))) = (adelicDegreeFunction h2 x).p (N - ((i : ℕ) + 1))) :
    ClampedDifferenceQuotient h2 w (LeviHermitianBasisMatrix I j) (4 * c * N) i x = (lq ((i : ℕ) + 1) (k.val * LeviHermitianBasisMatrix I j * (k⁻¹ : GC N).val)).re := by
  obtain ⟨g1, g2⟩ := gaps_pos hg hr hI h1 hd hf H2 hx hS h
  have a := q_der (Y := LeviHermitianBasisLie I j) hg hr hI h1 hd hf H2 (Pp_Yp j).1 (hcl j) hx hS h
  have b' := (dq h1 h2 E N x w (LeviHermitianBasisMatrix I j) i (Pp_Yp j).1 g1 g2).2 b k hb hk e d1 d2
  exact a.unique b'
include hg hr hI h1 hd hf H2 hF hcl in
theorem Hi_zero (lz : LeviLinearFormVanishes) (pk : LeviCompactPreservesHermitian) {i : Fin (N / 2)} (hi : (i : ℕ) + 1 ∈ I) {β : AdelicGeneralLinear E N → AdelicGeneralLinear E N}
    (hβ : IwP I (I ∪ {(i : ℕ) + 1, N - ((i : ℕ) + 1)}) β) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I) :
    IndexedDerivativeTerm h2 I G w r ψ (4 * c * N) i m = 0 := by
  by_contra h
  obtain ⟨hS, hd0, hst⟩ := Hi_sup hI hF hm h
  have hmem : N - ((i : ℕ) + 1) ∈ I := hI.2 _ hi
  have sub : ({(i : ℕ) + 1, N - ((i : ℕ) + 1)} : Finset ℕ) ⊆ I := fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  obtain ⟨k, hk, e1, e2⟩ := hβ m hm
  obtain ⟨kK, kM⟩ := complex_component_mem_of_mem_KM hk w
  have ew : m.1.2 w = (β m).1.2 w * k.1.2 w := by
    have : m = β m * k := by rw [e1]; group
    exact congrArg (fun z : AdelicGeneralLinear E N => z.1.2 w) this
  have bq : isBlockUpperTriangularFor {(i : ℕ) + 1, N - ((i : ℕ) + 1)} ((β m).1.2 w).val :=
    blk_sub (Finset.Subset.trans sub Finset.subset_union_left) ((mem_adelicParabolic.1 e2).2.1 w)
  have s1 := standardIndicator_eq_one_iff.1 hst
  apply h
  unfold IndexedDerivativeTerm
  refine Finset.sum_eq_zero fun j _ => ?_
  have e3 : Hij h2 I G w (LeviHermitianBasisMatrix I j) (4 * c * N) i m = 0 := by
    unfold Hij
    rw [clampedDifferenceQuotient_lq hg hr hI h1 hd hf H2 hcl hm hS hd0 j bq kK ew (s1 _ hi) (s1 _ hmem),
      lz N I hI _ hi _ (pk N I _ kK kM _ (Pp_Yp j))]
    simp
  simp [e3]
include hg hr hI h1 hd hf hN H2 hF hcl in
theorem ker_lq (pk : LeviCompactPreservesHermitian) {i : Fin (N / 2)} {I' : Finset ℕ} (hsub : ({(i : ℕ) + 1, N - ((i : ℕ) + 1)} : Finset ℕ) ⊆ I') {β : AdelicGeneralLinear E N → AdelicGeneralLinear E N}
    (hβ : IwP I I' β) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I) (hd0 : fderiv ℝ G (halfPolygonVector h2 m) (Pi.single i 1) ≠ 0) (hst : standardFlagPolygonIndicator h2 I' m = 1) :
    ∑ j, ((ClampedDifferenceQuotient h2 w (LeviHermitianBasisMatrix I j) (4 * c * N) i m : ℝ) : ℂ) * Kf I w r (fA ψ (LeviHermitianBasisMatrix I j)) m =
      Kf I w r (fun y => lq ((i : ℕ) + 1) (ψ y)) (β m) := by
  obtain ⟨k, hk, e1, e2⟩ := hβ m hm
  obtain ⟨kK, kM⟩ := complex_component_mem_of_mem_KM hk w
  have ykp : ∀ p : ↥(RationalLevi E (N := N) I) × ℤ, yy (β m) p = (thJ k⁻¹)⁻¹ * yy m p * k⁻¹ := fun p => by rw [e1, yy_mul_right]
  have rp : ∀ p : ↥(RationalLevi E (N := N) I) × ℤ, r (yy (β m) p) = r (yy m p) := fun p => by
    rw [ykp]; exact hr.kv _ (inv_mem hk) _ (twistedConjugate_mem hI hm p)
  have wp : ∀ p : ↥(RationalLevi E (N := N) I) × ℤ, ψ ((yy (β m) p).1.2 w) = (k.1.2 w).val * ψ ((yy m p).1.2 w) * ((k.1.2 w)⁻¹ : GC N).val := fun p => by
    rw [ykp, comp_conj]
    have := hF.eqv (k.1.2 w)⁻¹ (inv_mem kK) (blockDiagonal_inv₂ kM) ((yy m p).1.2 w) ((mem_adelicLevi.1 (twistedConjugate_mem hI hm p)).2.1 w)
    simpa using this
  obtain ⟨S, hS'⟩ := Kf_fin hr hI h1 hN (isCompact_singleton (x := m))
  have sS : ∀ p : ↥(RationalLevi E (N := N) I) × ℤ, yy m p ∈ Cr → p ∈ S := hS' m rfl
  have lq0 : lq ((i : ℕ) + 1) (0 : ComplexSquareMatrix N) = 0 := (lqLinearMap N _).map_zero
  have rhs : Kf I w r (fun y => lq ((i : ℕ) + 1) (ψ y)) (β m) =
      ∑ p ∈ S, lq ((i : ℕ) + 1) ((k.1.2 w).val * ψ ((yy m p).1.2 w) * ((k.1.2 w)⁻¹ : GC N).val) * r (yy m p) := by
    rw [Kf_eq]
    simp only [wp, rp]
    refine tsum_eq_sum fun p hp => ?_
    by_contra t
    have a := left_ne_zero_of_mul t
    have b := right_ne_zero_of_mul t
    have ψ0 : ψ ((yy m p).1.2 w) ≠ 0 := fun e => a (by rw [e]; simpa using lq0)
    have hy := twistedConjugate_mem hI hm p
    exact hp (sS p (hr.sup _ hy b (hF.supp _ ((mem_adelicLevi.1 hy).2.1 w) ψ0)))
  rw [rhs]
  by_cases hS : IsInKernelSupport I w r R m
  · have ew : m.1.2 w = (β m).1.2 w * k.1.2 w := by
      have : m = β m * k := by rw [e1]; group
      exact congrArg (fun z : AdelicGeneralLinear E N => z.1.2 w) this
    have bq : isBlockUpperTriangularFor {(i : ℕ) + 1, N - ((i : ℕ) + 1)} ((β m).1.2 w).val := blk_sub hsub ((mem_adelicParabolic.1 e2).2.1 w)
    have s1 := standardIndicator_eq_one_iff.1 hst
    have m1 : (i : ℕ) + 1 ∈ I' := hsub (by simp)
    have m2 : N - ((i : ℕ) + 1) ∈ I' := hsub (by simp)
    have hB : ∀ j, ((ClampedDifferenceQuotient h2 w (LeviHermitianBasisMatrix I j) (4 * c * N) i m : ℝ) : ℂ) = lq ((i : ℕ) + 1) ((k.1.2 w).val * LeviHermitianBasisMatrix I j * ((k.1.2 w)⁻¹ : GC N).val) := fun j => by
      rw [clampedDifferenceQuotient_lq hg hr hI h1 hd hf H2 hcl hm hS hd0 j bq kK ew (s1 _ m1) (s1 _ m2)]
      exact lq_real _ (pk N I _ kK kM _ (Pp_Yp j)).1
    simp only [hB, Kf_sum hr hI h1 hN (BS_fA_of_fldM hF _) hm sS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    obtain ⟨A, A', hA, hA', e⟩ := hF.val ((yy m p).1.2 w)
    have ex := eq_sum_trace_smul_Yp hA hA'
    rw [← e] at ex
    conv_rhs => rw [ex]
    rw [Matrix.mul_sum, Finset.sum_mul, ← lqLinearMap_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, map_smul, smul_eq_mul, lqLinearMap_apply]
    show _ * ((LeviHermitianBasisMatrix I j * ψ ((yy m p).1.2 w)).trace * r (yy m p)) = _
    ring
  · have z : ∀ j, Kf I w r (fA ψ (LeviHermitianBasisMatrix I j)) m = 0 := fun j => by
      by_contra t; exact hS (Kf_sup hI (BS_fA_of_fldM hF _) hm t)
    simp only [z, mul_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun p _ => ?_).symm
    by_contra t
    have a := left_ne_zero_of_mul t
    have b := right_ne_zero_of_mul t
    have ψ0 : ψ ((yy m p).1.2 w) ≠ 0 := fun e => a (by rw [e]; simpa using lq0)
    have hy := twistedConjugate_mem hI hm p
    exact hS ⟨p, b, hF.supp _ ((mem_adelicLevi.1 hy).2.1 w) ψ0⟩
end pt
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open WeightedUnfolding (component_blockDiagonal_of_mem_adelicLevi snd_blk lipF finiteLipschitz_le_lipschitz lip_parts cL ball_cpt)
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
  {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {w : AutomorphicRepresentationsGL.CP E} {t : ProductTestFunction₄ E N}
theorem complexPlaceInclusion_apply_of_ne (g : GC N) {v : AutomorphicRepresentationsGL.CP E} (h : v ≠ w) : (AutomorphicRepresentationsGL.jC w g : AdelicGeneralLinear E N).1.2 v = 1 := by
  classical
  simp [AutomorphicRepresentationsGL.jC, Pi.mulSingle_eq_of_ne h]
theorem jC_snd_eq_one (g : GC N) : (AutomorphicRepresentationsGL.jC w g : AdelicGeneralLinear E N).2 = 1 := by
  simp [AutomorphicRepresentationsGL.jC]
theorem ne_zero_of_complementaryProduct_ne_zero {y : AdelicGeneralLinear E N} (h : rs t w y ≠ 0) : (∀ v, v ≠ w → t.fi v (y.1.2 v) ≠ 0) ∧ t.ff y.2 ≠ 0 := by
  classical
  unfold rs at h
  refine ⟨fun v hv => ?_, right_ne_zero_of_mul h⟩
  exact (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h)) v (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)
theorem complementaryProduct_congr {y y' : AdelicGeneralLinear E N} (h : ∀ v, v ≠ w → t.fi v (y.1.2 v) = t.fi v (y'.1.2 v)) (hf : t.ff y.2 = t.ff y'.2) :
    rs t w y = rs t w y' := by
  classical
  unfold rs
  rw [hf]
  congr 1
  exact Finset.prod_congr rfl fun v hv => h v (Finset.ne_of_mem_erase hv)
theorem fn_split (t : ProductTestFunction₄ E N) (w : AutomorphicRepresentationsGL.CP E) (y : AdelicGeneralLinear E N) : t.fn y = t.fi w (y.1.2 w) * rs t w y := by
  classical
  unfold ProductTestFunction₄.fn rs
  rw [← mul_assoc, Finset.mul_prod_erase _ (fun v => t.fi v (y.1.2 v)) (Finset.mem_univ w)]
theorem update_fn_eq_mul_complementaryProduct (t : ProductTestFunction₄ E N) (w : AutomorphicRepresentationsGL.CP E) (f : GC N → ℂ) (y : AdelicGeneralLinear E N) : (t.upd w f).fn y = f (y.1.2 w) * rs t w y := by
  classical
  rw [fn_split]
  have e : (t.upd w f).fi w = f := by simp [ProductTestFunction₄.upd]
  rw [e]
  congr 1
  unfold rs
  congr 1
  refine Finset.prod_congr rfl fun v hv => ?_
  have : (t.upd w f).fi v = t.fi v := by simp [ProductTestFunction₄.upd, Function.update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [this]
section lev
variable (ht : LeviLevelData I I J R r B {w}ᶜ t)
include ht
theorem awayFromPlace_ball {y : AdelicGeneralLinear E N} (hy : y ∈ AdelicLevi₂ E (N := N) I) (h : rs t w y ≠ 0) (hb : memExpEntryBall R (y.1.2 w)) (v : AutomorphicRepresentationsGL.CP E) : memExpEntryBall R (y.1.2 v) := by
  by_cases e : v = w
  · rw [e]; exact hb
  · exact ht.sup v (by simpa using e) _ (component_blockDiagonal_of_mem_adelicLevi hy v) ((ne_zero_of_complementaryProduct_ne_zero h).1 v e)
theorem lipschitz_awayFromPlace_size_bound (hN : 1 ≤ N) (hR : 1 ≤ R) {z : AdelicGeneralLinear E N} (hz : z ∈ AdelicLevi₂ E (N := N) I) (h : rs t w z ≠ 0) (hw : memExpEntryBall R (z.1.2 w)) :
    lip z ≤ cL N E * R ∧ lip z⁻¹ ≤ cL N E * R := by
  have h2 := (ne_zero_of_complementaryProduct_ne_zero h).2
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 ≤ Real.log N := Real.log_nonneg hN'
  have hb := awayFromPlace_ball ht hz h hw
  obtain ⟨f1, f2⟩ := ht.finite_support_condition _ (snd_blk hz) h2
  have hc : ((Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) * (2 * (Real.log N + R)) + R) ≤ cL N E * R := by
    unfold cL
    have : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := Nat.cast_nonneg _
    have : (Real.log N + R) ≤ (Real.log N + 1) * R := by nlinarith
    nlinarith
  constructor
  · exact (lip_parts hN (by linarith) (fun w a b => (hb w a b).2) ((finiteLipschitz_le_lipschitz _).trans f1)).trans hc
  · have e : (((1, 1), z.2⁻¹) : AdelicGeneralLinear E N) = (((1, 1), z.2) : AdelicGeneralLinear E N)⁻¹ := by simp [Prod.inv_mk]
    have f3 : lipF (z⁻¹).2 ≤ R := by
      have := finiteLipschitz_le_lipschitz (E := E) (N := N) z.2⁻¹
      rw [e] at this
      exact this.trans f2
    refine (lip_parts hN (by linarith) (fun w a b => ?_) f3).trans hc
    have := (hb w a b).1
    simpa using this
theorem exists_isCompact_rs : ∃ C : Set (AdelicGeneralLinear E N), IsCompact C ∧ ∀ z ∈ AdelicLevi₂ E (N := N) I, rs t w z ≠ 0 → memExpEntryBall R (z.1.2 w) → z ∈ C := by
  obtain ⟨Q, hQ, hq⟩ := ht.finite_compactSupport
  have : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨no_real⟩
  refine ⟨(Set.univ ×ˢ Set.pi Set.univ fun _ => {g : GC N | memExpEntryBall R g}) ×ˢ Q,
    ((isCompact_univ.prod (isCompact_univ_pi fun _ => ball_cpt R))).prod hQ, fun z hz h hw => ?_⟩
  exact ⟨⟨trivial, fun v _ => awayFromPlace_ball ht hz h hw v⟩, hq _ (snd_blk hz) (ne_zero_of_complementaryProduct_ne_zero h).2⟩
theorem continuousOn_complementaryProduct (hJ : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) :
    ContinuousOn (rs t w) ((AdelicLevi₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) := by
  classical
  unfold rs
  refine ContinuousOn.mul (continuousOn_finsetProd _ fun v hv => ?_) ?_
  · intro x hx
    have hvw : v ∈ ({w}ᶜ : Set (AutomorphicRepresentationsGL.CP E)) := by simpa using Finset.ne_of_mem_erase hv
    obtain ⟨F, hF, he⟩ := ht.sm v hvw (x.1.2 v) (component_blockDiagonal_of_mem_adelicLevi hx v)
    have hc : Continuous fun z : AdelicGeneralLinear E N => z.1.2 v := (continuous_apply v).comp (continuous_snd.comp continuous_fst)
    have c1 : ContinuousWithinAt (fun z : AdelicGeneralLinear E N => F ((z.1.2 v : GC N) : Matrix (Fin N) (Fin N) ℂ))
        ((AdelicLevi₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) x :=
      (hF.continuous.comp (Units.continuous_val.comp hc)).continuousWithinAt
    refine c1.congr_of_eventuallyEq ?_ (he.self_of_nhds (component_blockDiagonal_of_mem_adelicLevi hx v))
    have he' := hc.continuousAt.eventually he
    filter_upwards [he'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hm
    exact hz (component_blockDiagonal_of_mem_adelicLevi hm v)
  · intro x hx
    have hc : Continuous fun z : AdelicGeneralLinear E N => x.2⁻¹ * z.2 := continuous_const.mul continuous_snd
    have h1 : ∀ᶠ z in 𝓝 x, x.2⁻¹ * z.2 ∈ J := by
      refine hc.continuousAt.eventually (hJ.mem_nhds ?_)
      simp [J.one_mem]
    have : ∀ᶠ z in 𝓝[((AdelicLevi₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N))] x, t.ff z.2 = t.ff x.2 := by
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hm
      have hb : isBlockDiagonalFor I (x.2⁻¹ * z.2).val := blockDiagonal_mul₄ (blockDiagonal_inv₂ (snd_blk hx)) (snd_blk hm)
      have := (ht.jinv _ hz hb x.2 (snd_blk hx)).2
      rwa [mul_inv_cancel_left] at this
    exact (tendsto_const_nhds.congr' (this.mono fun z hz => hz.symm) : Tendsto _ _ (𝓝 (t.ff x.2)))
theorem awayFromPlace_compact_invariant {k z : AdelicGeneralLinear E N} (hk : k ∈ LeviMaximalCompact₃ E (N := N) I) (hz : z ∈ AdelicLevi₂ E (N := N) I) :
    rs t w ((thJ k)⁻¹ * z * k) = rs t w z := by
  refine complementaryProduct_congr (fun v hv => ?_) (ht.finite_invariance k hk z.2 (snd_blk hz))
  obtain ⟨p, q⟩ := complex_component_mem_of_mem_KM hk v
  have := ht.inv v (by simpa using hv) (k.1.2 v) p q (z.1.2 v) (component_blockDiagonal_of_mem_adelicLevi hz v)
  rw [localInvolution_eq_revStarInv] at this
  rw [← this, adelicInvolution_eq_revStarInv]
  rfl
end lev
theorem levelDataSplitAwayFromPlace_holds : LevelDataSplitAwayFromPlace := by
  intro E _ _ _ N I J hN hI hJ
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  refine ⟨cL N E, ?_, fun r R B w t hR ht => ?_⟩
  · unfold cL
    have : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := Nat.cast_nonneg _
    have : 0 ≤ (Fintype.card (AutomorphicRepresentationsGL.CP E) : ℝ) * (2 * (Real.log N + 1)) := by positivity
    linarith
  · obtain ⟨C, hC, hs⟩ := exists_isCompact_rs ht
    refine ⟨C, ⟨hC, continuousOn_complementaryProduct ht hJ, fun y g => ?_, fun y g => ?_, hs, fun y hy h hb => lipschitz_awayFromPlace_size_bound ht hN hR hy h hb,
      fun k hk y hy => awayFromPlace_compact_invariant ht hk hy⟩, fun f y => update_fn_eq_mul_complementaryProduct t w f y, fun y => fn_split t w y⟩
    · refine complementaryProduct_congr (fun v hv => ?_) ?_
      · simp [complexPlaceInclusion_apply_of_ne g hv]
      · simp [jC_snd_eq_one g]
    · refine complementaryProduct_congr (fun v hv => ?_) ?_
      · simp [complexPlaceInclusion_apply_of_ne g hv]
      · simp [jC_snd_eq_one g]
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
theorem int_inv {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
    {Γ : Subgroup G} [Countable Γ] {α : G → ℝ} (hα : Wt Γ α) {C : Set G} (hC : MeasurableSet C) (hf : μ C ≠ ⊤) {H : G → ℂ}
    (hH : Measurable H) (hi : ∀ γ ∈ Γ, ∀ m, H (γ * m) = H m) {b : ℝ} (hb : ∀ m ∈ C, ‖H m‖ ≤ b)
    (hs : ∀ m, H m ≠ 0 → ∃ γ ∈ Γ, γ * m ∈ C) : Integrable (fun m => (α m : ℂ) * H m) μ := by
  have i0 : Integrable (fun m => α m * ‖H m‖) μ := by
    refine int_sat hα hC hf hH.norm (c := max b 0) (fun m => ?_) fun m h => hs m fun e => h (by simp [e])
    rw [abs_of_nonneg (norm_nonneg _)]
    by_cases z : H m = 0
    · simp [z]
    obtain ⟨γ, hγ, hin⟩ := hs m z
    rw [← hi γ hγ m]
    exact (hb _ hin).trans (le_max_left _ _)
  refine i0.mono' ((Complex.measurable_ofReal.comp hα.1).mul hH).aestronglyMeasurable (.of_forall fun m => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hα.2.1 m)]
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Finset ℕ}
section k
variable {w : AutomorphicRepresentationsGL.CP E} {r : AdelicGeneralLinear E N → ℂ} {R R' : ℝ} {Cr : Set (AdelicGeneralLinear E N)} {ψ : GC N → ComplexSquareMatrix N} {rr : ℕ} {Bd : ℝ}
theorem kernel_of_divergence (hr : IsAwayFromPlaceFactor I w r R R' Cr) (hI : IsThetaStableBreakSet N I) (h1 : DegreeInvariance) (hN : 1 ≤ N) (hF : IsLeviAdmissibleField I ψ R rr Bd) {tf : GC N → ℂ}
    (hdiv : ∀ y : GC N, inM I y.val → tf y = dv ψ y) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I) :
    Kf I w r tf m = ∑ j, DK I w r (LeviHermitianBasisLie I j) (fA ψ (LeviHermitianBasisMatrix I j)) m := by
  have hs : ∀ A : ComplexSquareMatrix N, IsSmoothAlongLevi (N := N) ∅ (fA ψ A) := hF.sm
  obtain ⟨S, hS'⟩ := Kf_fin hr hI h1 hN (isCompact_singleton (x := m))
  have sS : ∀ p, yy m p ∈ Cr → p ∈ S := hS' m rfl
  have dk : ∀ j, DK I w r (LeviHermitianBasisLie I j) (fA ψ (LeviHermitianBasisMatrix I j)) m = ∑ p ∈ S, twJ (LeviHermitianBasisLie I j) (fA ψ (LeviHermitianBasisMatrix I j)) ((yy m p).1.2 w) * r (yy m p) := fun j => by
    refine tsum_eq_sum fun p hp => ?_
    by_contra t
    have hy := twistedConjugate_mem hI hm p
    exact hp (sS p (hr.sup _ hy (right_ne_zero_of_mul t) (tw_ball hI (hs _) (BS_fA_of_fldM hF _) (LeviHermitianBasisLie I j) (Pp_Yp j).2.1
      ((mem_adelicLevi.1 hy).2.1 w) (left_ne_zero_of_mul t))))
  have tv : ∀ p, tf ((yy m p).1.2 w) = ∑ j, twJ (LeviHermitianBasisLie I j) (fA ψ (LeviHermitianBasisMatrix I j)) ((yy m p).1.2 w) := fun p => by
    rw [hdiv _ ((mem_adelicLevi.1 (twistedConjugate_mem hI hm p)).2.1 w)]
    exact divergence_eq_sum_leviHermitianBasis hs hF.val _
  simp only [dk]
  rw [Finset.sum_comm, Kf_eq]
  rw [tsum_eq_sum (s := S) fun p hp => ?_]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [tv, Finset.sum_mul]
  · by_contra t
    have hy := twistedConjugate_mem hI hm p
    have a := left_ne_zero_of_mul t
    rw [tv] at a
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero a
    exact hp (sS p (hr.sup _ hy (right_ne_zero_of_mul t) (tw_ball hI (hs _) (BS_fA_of_fldM hF _) (LeviHermitianBasisLie I j) (Pp_Yp j).2.1
      ((mem_adelicLevi.1 hy).2.1 w) hj)))
end k
end FundamentalDomainFolding
end C
end TwistedTraceFormula
end
end
