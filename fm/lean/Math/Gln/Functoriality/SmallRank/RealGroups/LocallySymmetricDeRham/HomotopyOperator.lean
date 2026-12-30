import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Defs
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.ParametricIntegrals
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FlowIndependence
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowPullbackHomotopy
variable {ι : Type} [Fintype ι] [LinearOrder ι]
abbrev ComplexExteriorVector (ι : Type) := Finset ι → ℂ
abbrev RealCoordinateSpace (ι : Type) := ι → ℝ
abbrev MM (ι : Type) := Matrix (Finset ι) (Finset ι) ℝ
def op0 (M : MM ι) : ComplexExteriorVector ι →ₗ[ℝ] ComplexExteriorVector ι :=
  { toFun := fun v => complexify₂ M *ᵥ v
    map_add' := fun v w => Matrix.mulVec_add _ _ _
    map_smul' := fun r v => by simpa using Matrix.mulVec_smul (complexify₂ M) r v }
theorem complexify_add (M M' : MM ι) : complexify₂ (M + M') = complexify₂ M + complexify₂ M' := by ext; simp
theorem complexify_smul₂ (r : ℝ) (M : MM ι) : complexify₂ (r • M) = (r : ℂ) • complexify₂ M := by ext; simp
def opLin : MM ι →ₗ[ℝ] ComplexExteriorVector ι →L[ℝ] ComplexExteriorVector ι :=
  { toFun := fun M => LinearMap.toContinuousLinearMap (op0 M)
    map_add' := fun M M' => by
      ext1 v; simp only [LinearMap.coe_toContinuousLinearMap', op0, LinearMap.coe_mk, AddHom.coe_mk, _root_.add_apply,
        complexify_add, Matrix.add_mulVec]
    map_smul' := fun r M => by
      ext1 v
      simp only [LinearMap.coe_toContinuousLinearMap', op0, LinearMap.coe_mk, AddHom.coe_mk, _root_.smul_apply,
        complexify_smul₂, Matrix.smul_mulVec, RingHom.id_apply]
      funext P; simp }
def opL : MM ι →L[ℝ] ComplexExteriorVector ι →L[ℝ] ComplexExteriorVector ι := LinearMap.toContinuousLinearMap opLin
theorem exteriorOperator_apply (M : MM ι) (v : ComplexExteriorVector ι) : opL M v = complexify₂ M *ᵥ v := rfl
theorem exteriorOperator_mul (M M' : MM ι) (v : ComplexExteriorVector ι) : opL (M * M') v = opL M (opL M' v) := by
  have e : complexify₂ (M * M') = complexify₂ M * complexify₂ M' := Matrix.map_mul (L := M) (M := M') (f := Complex.ofRealHom)
  simp only [exteriorOperator_apply, Matrix.mulVec_mulVec, e]
theorem exteriorOperator_one (v : ComplexExteriorVector ι) : opL (1 : MM ι) v = v := by
  have : complexify₂ (1 : MM ι) = 1 := by ext P Q; by_cases h : P = Q <;> simp [Matrix.one_apply, h]
  rw [exteriorOperator_apply, this, Matrix.one_mulVec]
theorem pi_sum (v : RealCoordinateSpace ι) : v = ∑ l, v l • (Pi.single l 1 : RealCoordinateSpace ι) := by
  funext i; simp [Finset.sum_apply, Pi.single_apply]
def aL : ((ℝ × RealCoordinateSpace ι) →L[ℝ] RealCoordinateSpace ι) →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun T => of fun j l => T ((0 : ℝ), Pi.single j 1) l
    map_add' := fun T T' => by ext; simp
    map_smul' := fun r T => by ext; simp }
theorem spatialJacobian_apply (T : (ℝ × RealCoordinateSpace ι) →L[ℝ] RealCoordinateSpace ι) (j l) : aL T j l = T ((0 : ℝ), Pi.single j 1) l := rfl
variable (Ψ : ℝ × RealCoordinateSpace ι → RealCoordinateSpace ι) (α : RealCoordinateSpace ι → ComplexExteriorVector ι)
def aM (z : ℝ × RealCoordinateSpace ι) : Matrix ι ι ℝ := aL (fderiv ℝ Ψ z)
def timeDerivative (z : ℝ × RealCoordinateSpace ι) : RealCoordinateSpace ι := fderiv ℝ Ψ z (1, 0)
def FlowPullbackForm (z : ℝ × RealCoordinateSpace ι) : ComplexExteriorVector ι := opL (Lam (aM Ψ z)) (α (Ψ z))
def HomotopyIntegrand₂ (z : ℝ × RealCoordinateSpace ι) : ComplexExteriorVector ι := opL (Lam (aM Ψ z) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (timeDerivative Ψ z)) (α (Ψ z))
variable {Ψ α}
def dfl (β : RealCoordinateSpace ι → ComplexExteriorVector ι) (y : RealCoordinateSpace ι) : ComplexExteriorVector ι := ∑ j, opL (eps ℝ j) (fderiv ℝ β y (Pi.single j 1))
def SmU (U : Set (RealCoordinateSpace ι)) (β : RealCoordinateSpace ι → ComplexExteriorVector ι) : Prop := ∀ y ∈ U, ContDiffAt ℝ ∞ β y
structure Fl (Ψ : ℝ × RealCoordinateSpace ι → RealCoordinateSpace ι) (U : Set (RealCoordinateSpace ι)) : Prop where
  op : IsOpen U
  sm : ∀ t, ∀ y ∈ U, ContDiffAt ℝ ∞ Ψ (t, y)
  mem : ∀ t, ∀ y ∈ U, Ψ (t, y) ∈ U
theorem contDiffAt_fderiv_flow {z} (h : ContDiffAt ℝ ∞ Ψ z) : ContDiffAt ℝ ∞ (fderiv ℝ Ψ) z := h.fderiv_right (by simp)
theorem contDiffAt_spatialJacobian {z} (h : ContDiffAt ℝ ∞ Ψ z) : ContDiffAt ℝ ∞ (aM Ψ) z := by
  have := aL.contDiff.contDiffAt.comp z (contDiffAt_fderiv_flow h); exact this
theorem contDiffAt_qv {z} (h : ContDiffAt ℝ ∞ Ψ z) : ContDiffAt ℝ ∞ (timeDerivative Ψ) z :=
  (contDiffAt_fderiv_flow h).clm_apply contDiffAt_const
theorem contDiffAt_exteriorPower_spatialJacobian {z} (h : ContDiffAt ℝ ∞ Ψ z) : ContDiffAt ℝ ∞ (fun z => Lam (aM Ψ z)) z :=
  UnitaryBaseChange.EulerPoincareKernelHomotopy.contDiff_Lam₂.contDiffAt.comp z (contDiffAt_spatialJacobian h)
theorem contDiffAt_pullbackForm {z} (h : ContDiffAt ℝ ∞ Ψ z) (ha : ContDiffAt ℝ ∞ α (Ψ z)) : ContDiffAt ℝ ∞ (FlowPullbackForm Ψ α) z := by
  have := (opL.contDiff.contDiffAt.comp z (contDiffAt_exteriorPower_spatialJacobian h)).clm_apply (ha.comp z h); exact this
theorem contDiffAt_homotopyIntegrand {z} (h : ContDiffAt ℝ ∞ Ψ z) (ha : ContDiffAt ℝ ∞ α (Ψ z)) : ContDiffAt ℝ ∞ (HomotopyIntegrand₂ Ψ α) z := by
  have := (opL.contDiff.contDiffAt.comp z ((contDiffAt_exteriorPower_spatialJacobian h).mul (UnitaryBaseChange.EulerPoincareKernelHomotopy.ioL.contDiff.contDiffAt.comp z (contDiffAt_qv h)))).clm_apply (ha.comp z h)
  exact this
theorem line (z w : ℝ × RealCoordinateSpace ι) : HasDerivAt (fun s : ℝ => z + s • w) w 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
theorem fd_line {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × RealCoordinateSpace ι → W} {z w v}
    (h : DifferentiableAt ℝ F z) (h' : HasDerivAt (fun s : ℝ => F (z + s • w)) v 0) : fderiv ℝ F z w = v :=
  (h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (line z w) (by simp)).unique h'
theorem hd_a {z} (h : ContDiffAt ℝ ∞ Ψ z) (w) :
    HasDerivAt (fun s : ℝ => aM Ψ (z + s • w)) (aL (fderiv ℝ (fderiv ℝ Ψ) z w)) 0 := by
  have h1 := ((contDiffAt_fderiv_flow h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (line z w) (by simp)
  exact aL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
theorem hasDerivAt_timeDerivative {z} (h : ContDiffAt ℝ ∞ Ψ z) (w) :
    HasDerivAt (fun s : ℝ => timeDerivative Ψ (z + s • w)) (fderiv ℝ (fderiv ℝ Ψ) z w (1, 0)) 0 := by
  have h1 := ((contDiffAt_fderiv_flow h).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (line z w) (by simp)
  simpa [timeDerivative, Function.comp_def] using h1.clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℝ), (0 : RealCoordinateSpace ι)))
theorem hasDerivAt_comp_flow_line {z} (h : ContDiffAt ℝ ∞ Ψ z) (ha : ContDiffAt ℝ ∞ α (Ψ z)) (w) :
    HasDerivAt (fun s : ℝ => α (Ψ (z + s • w))) (fderiv ℝ α (Ψ z) (fderiv ℝ Ψ z w)) 0 := by
  have h1 := (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (line z w) (by simp)
  have h2 := (ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  simpa [Function.comp_def] using h2
theorem fderiv_flowPullbackForm {z} (h : ContDiffAt ℝ ∞ Ψ z) (ha : ContDiffAt ℝ ∞ α (Ψ z)) (w) :
    fderiv ℝ (FlowPullbackForm Ψ α) z w = opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL (aM Ψ z) (aL (fderiv ℝ (fderiv ℝ Ψ) z w))) (α (Ψ z)) +
      opL (Lam (aM Ψ z)) (fderiv ℝ α (Ψ z) (fderiv ℝ Ψ z w)) := by
  refine fd_line ((contDiffAt_pullbackForm h ha).differentiableAt (by simp)) ?_
  have h1 := UnitaryBaseChange.EulerPoincareKernelHomotopy.hasDerivAt_Lam₂ (hd_a h w)
  have h2 := opL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h5 := h2.clm_apply (hasDerivAt_comp_flow_line h ha w)
  simp only [zero_smul, add_zero, Function.comp_def] at h5
  exact h5
theorem fd_HT {z} (h : ContDiffAt ℝ ∞ Ψ z) (ha : ContDiffAt ℝ ∞ α (Ψ z)) (w) :
    fderiv ℝ (HomotopyIntegrand₂ Ψ α) z w = opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL (aM Ψ z) (aL (fderiv ℝ (fderiv ℝ Ψ) z w)) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (timeDerivative Ψ z) +
        Lam (aM Ψ z) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (fderiv ℝ (fderiv ℝ Ψ) z w (1, 0))) (α (Ψ z)) +
      opL (Lam (aM Ψ z) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (timeDerivative Ψ z)) (fderiv ℝ α (Ψ z) (fderiv ℝ Ψ z w)) := by
  refine fd_line ((contDiffAt_homotopyIntegrand h ha).differentiableAt (by simp)) ?_
  have h1 := UnitaryBaseChange.EulerPoincareKernelHomotopy.hasDerivAt_Lam₂ (hd_a h w)
  have h3 := UnitaryBaseChange.EulerPoincareKernelHomotopy.ioL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_timeDerivative h w)
  have h4 := h1.fun_mul h3
  have h2 := opL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  have h5 := h2.clm_apply (hasDerivAt_comp_flow_line h ha w)
  simp only [zero_smul, add_zero, Function.comp_def] at h5
  exact h5
theorem exteriorOperator_add (M M' : MM ι) (v : ComplexExteriorVector ι) : opL (M + M') v = opL M v + opL M' v := by simp
theorem exteriorOperator_sub (M M' : MM ι) (v : ComplexExteriorVector ι) : opL (M - M') v = opL M v - opL M' v := by simp
theorem exteriorOperator_smul (r : ℝ) (M : MM ι) (v : ComplexExteriorVector ι) : opL (r • M) v = r • opL M v := by simp
theorem exteriorOperator_sum {I : Type} (s : Finset I) (f : I → MM ι) (v : ComplexExteriorVector ι) : opL (∑ i ∈ s, f i) v = ∑ i ∈ s, opL (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]
theorem alg_eps (a : Matrix ι ι ℝ) (K1 : ι → ComplexExteriorVector ι) :
    ∑ j, opL (eps ℝ j) (opL (Lam a) (∑ l, a j l • K1 l)) = opL (Lam a) (∑ l, opL (eps ℝ l) (K1 l)) := by
  simp only [map_sum, map_smul, ← exteriorOperator_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Lam_eps, Finset.sum_mul, exteriorOperator_sum]
  simp only [smul_mul_assoc, exteriorOperator_smul]
theorem sum_eps_exteriorPower_comm (a : Matrix ι ι ℝ) (r : ι → Matrix ι ι ℝ) (h : ∀ j i l, r j i l = r i j l) (K : ComplexExteriorVector ι) (K1 : ι → ComplexExteriorVector ι) :
    ∑ j, opL (eps ℝ j) (opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL a (r j)) K + opL (Lam a) (∑ l, a j l • K1 l)) =
      opL (Lam a) (∑ l, opL (eps ℝ l) (K1 l)) := by
  simp only [map_add, Finset.sum_add_distrib, alg_eps]
  have h0 := congrArg (fun M => opL M K) (UnitaryBaseChange.EulerPoincareKernelHomotopy.sum_eps_mul_dL_eq_zero a r h)
  simp only [exteriorOperator_sum, exteriorOperator_mul, map_zero] at h0
  rw [h0]; simp
theorem alg_ht (a b : Matrix ι ι ℝ) (r : ι → Matrix ι ι ℝ) (h : ∀ j i l, r j i l = r i j l) (q : RealCoordinateSpace ι) (K : ComplexExteriorVector ι)
    (K1 : ι → ComplexExteriorVector ι) :
    ∑ j, opL (eps ℝ j) (opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL a (r j) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q + Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (b j)) K +
        opL (Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q) (∑ l, a j l • K1 l)) + opL (Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q) (∑ l, opL (eps ℝ l) (K1 l)) =
      opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL a b) K + opL (Lam a) (∑ l, q l • K1 l) := by
  have T1 : ∑ j, eps ℝ j * (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL a (r j) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q + Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (b j)) = UnitaryBaseChange.EulerPoincareKernelHomotopy.dL a b := by
    simpa using UnitaryBaseChange.EulerPoincareKernelHomotopy.cartan a b r h q 1 (fun _ => 0) (fun _ => 0)
  have T2 : ∀ l0, ∑ j, a j l0 • (eps ℝ j * (Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q)) = q l0 • Lam a - Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q * eps ℝ l0 := fun l0 => by
    have := UnitaryBaseChange.EulerPoincareKernelHomotopy.cartan a b r h q 0 (fun l => if l = l0 then 1 else 0) (fun _ => 0)
    simpa [smul_ite, Finset.sum_ite_eq', mul_assoc] using this
  have h1 : ∑ j, opL (eps ℝ j) (opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL a (r j) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q + Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (b j)) K) = opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL a b) K := by
    rw [← T1, exteriorOperator_sum]; simp only [exteriorOperator_mul]
  have h2 : ∀ l, ∑ j, a j l • opL (eps ℝ j) (opL (Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q) (K1 l)) + opL (Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q) (opL (eps ℝ l) (K1 l)) =
      q l • opL (Lam a) (K1 l) := fun l => by
    have := congrArg (fun M => opL M (K1 l)) (T2 l)
    simp only [exteriorOperator_sum, exteriorOperator_smul, exteriorOperator_sub, exteriorOperator_mul] at this
    simp only [exteriorOperator_mul] at *
    rw [this]; abel
  have s1 : ∑ j, opL (eps ℝ j) (opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL a (r j) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q + Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (b j)) K +
        opL (Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q) (∑ l, a j l • K1 l)) =
      ∑ j, opL (eps ℝ j) (opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL a (r j) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q + Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (b j)) K) +
      ∑ j, opL (eps ℝ j) (opL (Lam a * UnitaryBaseChange.EulerPoincareKernelHomotopy.io q) (∑ l, a j l • K1 l)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => map_add _ _ _
  rw [s1, h1, add_assoc]
  congr 1
  simp only [map_sum, map_smul]
  simp only [← h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem fa (T : RealCoordinateSpace ι →L[ℝ] ComplexExteriorVector ι) (v : RealCoordinateSpace ι) : T v = ∑ l, v l • T (Pi.single l 1) := by
  conv_lhs => rw [pi_sum v]
  simp [map_sum, map_smul]
theorem fd_sl {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × RealCoordinateSpace ι → W} {t : ℝ} {y : RealCoordinateSpace ι}
    (h : DifferentiableAt ℝ F (t, y)) (v) : fderiv ℝ (fun y => F (t, y)) y v = fderiv ℝ F (t, y) (0, v) := by
  have := h.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  have e := this.fderiv
  simp only [Function.comp_def] at e
  rw [e]; simp
theorem hess_symm {z} (h : ContDiffAt ℝ ∞ Ψ z) (v w) :
    fderiv ℝ (fderiv ℝ Ψ) z v w = fderiv ℝ (fderiv ℝ Ψ) z w v :=
  (h.isSymmSndFDerivAt (by simp; skip)).eq v w
abbrev ej (j : ι) : ℝ × RealCoordinateSpace ι := ((0 : ℝ), Pi.single j 1)
theorem exteriorDeriv_flowPullbackForm {U} (hF : Fl Ψ U) (hα : SmU U α) {t y} (hy : y ∈ U) :
    dfl (fun y => FlowPullbackForm Ψ α (t, y)) y = FlowPullbackForm Ψ (dfl α) (t, y) := by
  have h := hF.sm t y hy
  have ha := hα _ (hF.mem t y hy)
  have e : ∀ j, fderiv ℝ (fun y => FlowPullbackForm Ψ α (t, y)) y (Pi.single j 1) =
      opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL (aM Ψ (t, y)) (aL (fderiv ℝ (fderiv ℝ Ψ) (t, y) (ej j)))) (α (Ψ (t, y))) +
      opL (Lam (aM Ψ (t, y))) (∑ l, aM Ψ (t, y) j l • fderiv ℝ α (Ψ (t, y)) (Pi.single l 1)) := fun j => by
    rw [fd_sl ((contDiffAt_pullbackForm h ha).differentiableAt (by simp)), fderiv_flowPullbackForm h ha, fa (fderiv ℝ α _)]; rfl
  simp only [dfl, e]
  exact sum_eps_exteriorPower_comm _ _ (fun j i l => by simp only [spatialJacobian_apply]; rw [hess_symm h]) _ _
theorem ht_d {U} (hF : Fl Ψ U) (hα : SmU U α) {t y} (hy : y ∈ U) :
    dfl (fun y => HomotopyIntegrand₂ Ψ α (t, y)) y + HomotopyIntegrand₂ Ψ (dfl α) (t, y) = fderiv ℝ (FlowPullbackForm Ψ α) (t, y) (1, 0) := by
  have h := hF.sm t y hy
  have ha := hα _ (hF.mem t y hy)
  have e : ∀ j, fderiv ℝ (fun y => HomotopyIntegrand₂ Ψ α (t, y)) y (Pi.single j 1) =
      opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.dL (aM Ψ (t, y)) (aL (fderiv ℝ (fderiv ℝ Ψ) (t, y) (ej j))) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (timeDerivative Ψ (t, y)) +
        Lam (aM Ψ (t, y)) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (aL (fderiv ℝ (fderiv ℝ Ψ) (t, y) (1, 0)) j)) (α (Ψ (t, y))) +
      opL (Lam (aM Ψ (t, y)) * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (timeDerivative Ψ (t, y))) (∑ l, aM Ψ (t, y) j l • fderiv ℝ α (Ψ (t, y)) (Pi.single l 1)) := fun j => by
    rw [fd_sl ((contDiffAt_homotopyIntegrand h ha).differentiableAt (by simp)), fd_HT h ha, fa (fderiv ℝ α _)]
    have : fderiv ℝ (fderiv ℝ Ψ) (t, y) ((0 : ℝ), Pi.single j 1) (1, 0) = aL (fderiv ℝ (fderiv ℝ Ψ) (t, y) (1, 0)) j := by
      funext l; rw [spatialJacobian_apply, hess_symm h]
    rw [this]; rfl
  rw [fderiv_flowPullbackForm h ha, fa (fderiv ℝ α _) (fderiv ℝ Ψ (t, y) (1, 0))]
  simp only [dfl, e]
  exact alg_ht _ _ _ (fun j i l => by simp only [spatialJacobian_apply]; rw [hess_symm h]) (timeDerivative Ψ (t, y)) _ _
theorem smooth_dfl {U} (hα : SmU U α) : SmU U (dfl α) := fun y hy => by
  have h1 := (hα y hy).fderiv_right (m := ∞) (by simp)
  refine ContDiffAt.sum fun j _ => ?_
  have := (opL (eps ℝ j)).contDiff.contDiffAt.comp y (h1.clm_apply (contDiffAt_const (c := (Pi.single j 1 : RealCoordinateSpace ι))))
  exact this
end FlowPullbackHomotopy
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowPullbackHomotopy
variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ψ : ℝ × RealCoordinateSpace ι → RealCoordinateSpace ι} {α : RealCoordinateSpace ι → ComplexExteriorVector ι}
theorem iv (R : ℝ) : ∃ (σ : ℝ) (Kc : Set ℝ), IsCompact Kc ∧ ∀ f : ℝ → ComplexExteriorVector ι, ∫ t in (0 : ℝ)..R, f t = σ • ∫ t in Kc, f t := by
  rcases le_total 0 R with h | h
  · exact ⟨1, Set.Icc 0 R, isCompact_Icc, fun f => by
      rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc, one_smul]⟩
  · exact ⟨-1, Set.Icc R 0, isCompact_Icc, fun f => by
      rw [intervalIntegral.integral_of_ge h, integral_Icc_eq_integral_Ioc, neg_one_smul]⟩
theorem continuous_fderiv_time {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × RealCoordinateSpace ι → W} {y : RealCoordinateSpace ι}
    (h : ∀ t, ContDiffAt ℝ ∞ F (t, y)) (w) : Continuous fun t => fderiv ℝ F (t, y) w :=
  continuous_iff_continuousAt.2 fun t => by
    have h1 := ((h t).fderiv_right (m := ∞) (by simp)).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => (t, y)) t := by fun_prop
    exact (ContinuousAt.comp (f := fun t : ℝ => (t, y)) h1 h2).clm_apply continuousAt_const
theorem cF {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : ℝ × RealCoordinateSpace ι → W} {y : RealCoordinateSpace ι}
    (h : ∀ t, ContDiffAt ℝ ∞ F (t, y)) : Continuous fun t => F (t, y) :=
  continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun t : ℝ => (t, y)) (h t).continuousAt (by fun_prop)
theorem exists_bump {U : Set (RealCoordinateSpace ι)} (hU : IsOpen U) {F : ℝ × RealCoordinateSpace ι → ComplexExteriorVector ι} (h : ∀ t, ∀ y ∈ U, ContDiffAt ℝ ∞ F (t, y))
    {y0 : RealCoordinateSpace ι} (hy : y0 ∈ U) : ∃ Θ : RealCoordinateSpace ι × ℝ → ComplexExteriorVector ι, ContDiff ℝ ∞ Θ ∧ ∀ᶠ y in 𝓝 y0, ∀ t, Θ (y, t) = F (t, y) := by
  obtain ⟨ε, e0, hε⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hy)
  let b : ContDiffBump y0 := ⟨ε / 2, ε, by positivity, by linarith⟩
  refine ⟨fun p => b p.1 • F (p.2, p.1), contDiff_iff_contDiffAt.2 fun p => ?_, ?_⟩
  · by_cases hp : p.1 ∈ U
    · have h1 : ContDiffAt ℝ ∞ (fun p : RealCoordinateSpace ι × ℝ => (p.2, p.1)) p := contDiffAt_snd.prodMk contDiffAt_fst
      have h2 : ContDiffAt ℝ ∞ (fun p : RealCoordinateSpace ι × ℝ => F (p.2, p.1)) p := ContDiffAt.comp p (h p.2 p.1 hp) h1
      exact (b.contDiff.contDiffAt.comp p contDiffAt_fst).smul h2
    · have : p.1 ∉ tsupport b := by rw [b.tsupport_eq]; exact fun h => hp (hε h)
      refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      have c1 : ContinuousAt (fun p : RealCoordinateSpace ι × ℝ => p.1) p := continuousAt_fst
      filter_upwards [c1.eventually (notMem_tsupport_iff_eventuallyEq.1 this)] with y hy using by simp [hy]
  · filter_upwards [b.eventuallyEq_one] with y hy t using by simp [hy]
theorem ht_int {U} (hF : Fl Ψ U) (hα : SmU U α) (R : ℝ) {y0} (hy : y0 ∈ U) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in (0 : ℝ)..R, HomotopyIntegrand₂ Ψ α (t, y)) y0 ∧
    dfl (fun y => ∫ t in (0 : ℝ)..R, HomotopyIntegrand₂ Ψ α (t, y)) y0 + ∫ t in (0 : ℝ)..R, HomotopyIntegrand₂ Ψ (dfl α) (t, y0) =
      FlowPullbackForm Ψ α (R, y0) - FlowPullbackForm Ψ α (0, y0) := by
  have sH : ∀ (β : RealCoordinateSpace ι → ComplexExteriorVector ι), SmU U β → ∀ t, ∀ y ∈ U, ContDiffAt ℝ ∞ (HomotopyIntegrand₂ Ψ β) (t, y) := fun β hβ t y hy =>
    contDiffAt_homotopyIntegrand (hF.sm t y hy) (hβ _ (hF.mem t y hy))
  have sP : ∀ t, ∀ y ∈ U, ContDiffAt ℝ ∞ (FlowPullbackForm Ψ α) (t, y) := fun t y hy =>
    contDiffAt_pullbackForm (hF.sm t y hy) (hα _ (hF.mem t y hy))
  obtain ⟨Θ, hΘ, hb⟩ := exists_bump hF.op (sH α hα) hy
  obtain ⟨σ, Kc, hK, hi⟩ := iv (ι := ι) R
  have eB : (fun y => ∫ t in (0 : ℝ)..R, Θ (y, t)) = fun y => σ • ∫ t in Kc, Θ (y, id t) := funext fun y => hi _
  have cB : ContDiff ℝ ∞ fun y => ∫ t in (0 : ℝ)..R, Θ (y, t) := by
    rw [eB]; exact (contDiff_infty_parametric_setIntegral volume hK continuous_id hΘ).const_smul σ
  have eq : (fun y => ∫ t in (0 : ℝ)..R, HomotopyIntegrand₂ Ψ α (t, y)) =ᶠ[𝓝 y0] fun y => ∫ t in (0 : ℝ)..R, Θ (y, t) := by
    filter_upwards [hb] with y hy
    simp only [hy]
  have fB : ∀ v, fderiv ℝ (fun y => ∫ t in (0 : ℝ)..R, HomotopyIntegrand₂ Ψ α (t, y)) y0 v =
      ∫ t in (0 : ℝ)..R, fderiv ℝ (HomotopyIntegrand₂ Ψ α) (t, y0) (0, v) := fun v => by
    have d0 := (((contDiff_infty_parametric_setIntegral volume hK continuous_id hΘ).differentiable (by simp)) y0).hasFDerivAt
    have d1 : fderiv ℝ (fun y => σ • ∫ t in Kc, Θ (y, id t)) y0 = σ • fderiv ℝ (fun y => ∫ t in Kc, Θ (y, id t)) y0 :=
      (d0.const_smul σ).fderiv
    rw [eq.fderiv_eq, eB, d1, _root_.smul_apply, par_fderiv volume hK continuous_id hΘ, hi]
    congr 1
    refine integral_congr_ae (.of_forall fun t => ?_)
    have e1 : (fun a => Θ (a, id t)) =ᶠ[𝓝 y0] fun a => HomotopyIntegrand₂ Ψ α (t, a) := by
      filter_upwards [hb] with y hy using hy t
    simp only [e1.fderiv_eq]
    exact fd_sl ((sH α hα t y0 hy).differentiableAt (by simp)) v
  refine ⟨cB.contDiffAt.congr_of_eventuallyEq eq, ?_⟩
  have ig : ∀ j : ι, IntervalIntegrable (fun t => fderiv ℝ (HomotopyIntegrand₂ Ψ α) (t, y0) (0, Pi.single j 1)) volume 0 R := fun j =>
    (continuous_fderiv_time (fun t => sH α hα t y0 hy) _).intervalIntegrable _ _
  have d1 : dfl (fun y => ∫ t in (0 : ℝ)..R, HomotopyIntegrand₂ Ψ α (t, y)) y0 =
      ∫ t in (0 : ℝ)..R, dfl (fun y => HomotopyIntegrand₂ Ψ α (t, y)) y0 := by
    have e : ∀ t, dfl (fun y => HomotopyIntegrand₂ Ψ α (t, y)) y0 = ∑ j, opL (eps ℝ j) (fderiv ℝ (HomotopyIntegrand₂ Ψ α) (t, y0) (0, Pi.single j 1)) := fun t =>
      Finset.sum_congr rfl fun j _ => by rw [fd_sl ((sH α hα t y0 hy).differentiableAt (by simp))]
    simp only [e]
    have e2 := intervalIntegral.integral_finsetSum (s := Finset.univ) (μ := volume) (a := 0) (b := R)
      (f := fun j t => opL (eps ℝ j) (fderiv ℝ (HomotopyIntegrand₂ Ψ α) (t, y0) (0, Pi.single j 1)))
      (fun j _ => ((opL (eps ℝ j)).continuous.comp (continuous_fderiv_time (fun t => sH α hα t y0 hy) _)).intervalIntegrable _ _)
    rw [e2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fB, (opL (eps ℝ j)).intervalIntegral_comp_comm (ig j)]
  have cD : Continuous fun t => HomotopyIntegrand₂ Ψ (dfl α) (t, y0) := cF fun t => sH _ (smooth_dfl hα) t y0 hy
  have cP : Continuous fun t => fderiv ℝ (FlowPullbackForm Ψ α) (t, y0) (1, 0) := continuous_fderiv_time (fun t => sP t y0 hy) _
  have cE : Continuous fun t => dfl (fun y => HomotopyIntegrand₂ Ψ α (t, y)) y0 := by
    have e : (fun t => dfl (fun y => HomotopyIntegrand₂ Ψ α (t, y)) y0) =
        fun t => fderiv ℝ (FlowPullbackForm Ψ α) (t, y0) (1, 0) - HomotopyIntegrand₂ Ψ (dfl α) (t, y0) := funext fun t => by
      rw [← ht_d hF hα hy]; abel
    rw [e]; exact cP.sub cD
  rw [d1, ← intervalIntegral.integral_add (cE.intervalIntegrable _ _) (cD.intervalIntegrable _ _)]
  simp only [ht_d hF hα hy]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => FlowPullbackForm Ψ α (t, y0)) (fun t _ => ?_) (cP.intervalIntegrable _ _)
  exact ((sP t y0 hy).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y0))
end FlowPullbackHomotopy
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowPullbackHomotopy
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ}
theorem pt_curve (x : G) {W : A} (hW : W ∈ S.g) {γ : ℝ → G} {s : ℝ} (h0 : γ s = x)
    (hd : HasDerivAt (fun t => S.r (γ t)) (S.r x * W) s) :
    HasDerivAt (fun t => S.pt (γ t)) (S.D x *ᵥ FlowProjection.proj S W) s := by
  obtain ⟨T, h1, -, h2⟩ := S.smooth_pt₂.exT x
  have e := h1 γ _ s h0 hd
  have eY : ∀ j, T (S.r x * (S.Y j).1) = fun i => S.D x i j := fun j => by rw [← h2]; rfl
  have eX : ∀ a, T (S.r x * (S.X a).1) = 0 := fun a => by rw [← h2]; exact S.dR_X_eq_zero_of_right_invariant (fun k h x => S.pt_R h x) a x
  obtain ⟨x', hx⟩ : InCompactLieAlgebra₂ S (W - noncompactCombination S (FlowProjection.proj S W)) := FlowProjection.inCompactLieAlgebra_sub_vecY_proj S hW
  generalize FlowProjection.proj S W = y at hx ⊢
  have hW' : W = noncompactCombination S y + ∑ a, x' a • (S.X a).1 := by rw [← hx]; abel
  have e2 : T (S.r x * W) = S.D x *ᵥ y := by
    rw [hW']
    simp only [mul_add, map_add, noncompactCombination, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, eY, eX]
    funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rwa [e2] at e
theorem exP (p : ParabolicData S) {y} (hy : y ∈ S.U) : ∃ q ∈ p.P, S.pt q = y := by
  obtain ⟨x, hx⟩ := S.trans y hy
  obtain ⟨h1, h2, h3⟩ := FlowProjection.compactPart_spec p x
  exact ⟨_, h1, (S.pt_R (inv_mem h2) x).trans hx⟩
open Classical in
def psi (p : ParabolicData S) (z : ℝ × RealCoordinateSpace ι) : RealCoordinateSpace ι :=
  if h : ∃ q ∈ p.P, S.pt q = z.2 then S.pt (h.choose * S.ex p.A0 z.1) else 0
theorem psi_eq (p : ParabolicData S) {q} (hq : q ∈ p.P) (t : ℝ) : psi p (t, S.pt q) = S.pt (q * S.ex p.A0 t) := by
  have h : ∃ q' ∈ p.P, S.pt q' = S.pt q := ⟨q, hq, rfl⟩
  simp only [psi]
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  set q' := h.choose
  have hm : q'⁻¹ * q ∈ S.K := S.pt_eq h2
  have hmP : q'⁻¹ * q ∈ p.P := mul_mem (inv_mem h1) hq
  have e : q * S.ex p.A0 t = q' * S.ex p.A0 t * (q'⁻¹ * q) := by
    rw [mul_assoc, ← p.cen _ hmP hm t, ← mul_assoc, mul_inv_cancel_left]
  rw [e, S.pt_R hm]
theorem contDiffAt_psi (p : ParabolicData S) (t : ℝ) {y0} (hy : y0 ∈ S.U) : ContDiffAt ℝ ∞ (psi p) (t, y0) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  obtain ⟨q0, hq0, rfl⟩ := exP p hy
  let g : RealCoordinateSpace ι → G := fun s => q0 * S.ex (∑ j, s j • FlowProjection.BasisVectorLieLift p j) 1
  have g0 : g 0 = q0 := by simp [g, LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_z]
  have gP : ∀ s, g s ∈ p.P := fun s => mul_mem hq0 (p.lp_ex _ (by
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (p.lie (Pi.single j 1)).choose_spec.1) 1)
  have cE : ContDiff ℝ ∞ (NormedSpace.exp : A → A) :=
    contDiff_iff_contDiffAt.2 fun a => (NormedSpace.exp_analytic a).contDiffAt
  have c : ContDiff ℝ ∞ fun s => S.r (g s) := by
    simp only [g, map_mul, S.r_ex]
    refine contDiff_const.mul (ContDiff.comp (g := NormedSpace.exp) cE ?_)
    simp only [Submodule.coe_sum, Submodule.coe_smul]; fun_prop
  have cg : Continuous g := S.emb.continuous_iff.2 c.continuous
  have q : ContDiffAt ℝ ∞ (fun s => S.pt (g s)) 0 := by
    obtain ⟨F, h1, h2⟩ := S.smooth_pt₂ (g 0)
    exact (h1.comp c).contDiffAt.congr_of_eventuallyEq (cg.continuousAt.eventually h2)
  have d := (q.differentiableAt (by simp)).hasFDerivAt
  have dt : (fderiv ℝ (fun s => S.pt (g s)) 0).det ≠ 0 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
    convert S.D_det q0
    ext i j
    have := (d.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : ι → ℝ)) (by simp)).deriv
    have e2 : ∀ t : ℝ, g (t • Pi.single j 1) = q0 * S.ex (FlowProjection.BasisVectorLieLift p j) t := fun t => by
      simp only [g]; congr 1; apply S.emb.injective; simp [S.r_ex, Pi.single_apply]
    simp only [Function.comp_def, id, e2, one_smul] at this
    have e3 := pt_curve (S := S) q0 (FlowProjection.BasisVectorLieLift p j).2 (γ := fun t => q0 * S.ex (FlowProjection.BasisVectorLieLift p j) t) (s := 0)
      (by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero]) (cR (L := S.toLG) _ q0)
    rw [FlowProjection.proj_basisVectorLieLift] at e3
    have e4 := congrFun (this.symm.trans e3.deriv) i
    simp [e4]
  rw [← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ dt] at d
  have i1 := q.to_localInverse d (by simp)
  have i2 := (q.hasStrictFDerivAt' d (by simp)).eventually_right_inverse
  have i3 := q.localInverse_apply_image d (by simp)
  simp only [g0] at i1 i2 i3
  obtain ⟨h, j1, j2⟩ : ∃ h : RealCoordinateSpace ι → RealCoordinateSpace ι, ContDiffAt ℝ ∞ h (S.pt q0) ∧ ∀ᶠ y in 𝓝 (S.pt q0), S.pt (g (h y)) = y :=
    ⟨_, i1, i2⟩
  let Mf : ℝ × RealCoordinateSpace ι → A := fun z => S.r (g (h z.2)) * NormedSpace.exp (z.1 • p.A0.1)
  have hM : ContDiffAt ℝ ∞ Mf (t, S.pt q0) := by
    have a1 : ContDiffAt ℝ ∞ (fun y => S.r (g (h y))) (S.pt q0) := by
      have := ContDiffAt.comp (S.pt q0) c.contDiffAt j1; exact this
    have a2 : ContDiffAt ℝ ∞ (fun z : ℝ × RealCoordinateSpace ι => S.r (g (h z.2))) (t, S.pt q0) := by
      have := ContDiffAt.comp (g := fun y => S.r (g (h y))) (f := fun z : ℝ × RealCoordinateSpace ι => z.2) (t, S.pt q0) a1 contDiffAt_snd
      exact this
    refine a2.mul (ContDiff.contDiffAt (ContDiff.comp (g := NormedSpace.exp) cE ?_))
    fun_prop
  have eP : Mf (t, S.pt q0) = S.r (g (h (S.pt q0)) * S.ex p.A0 t) := by simp [Mf, S.r_ex]
  have a1 : ContDiffAt ℝ ∞ (fun M => S.act M 0) (Mf (t, S.pt q0)) := by
    rw [eP]
    exact ((S.actionSmooth _ 0 S.U_zero).of_le le_top).comp _ (f := fun M : A => (M, (0 : ι → ℝ))) (by fun_prop)
  have a3 := ContDiffAt.comp (g := fun M => S.act M 0) (f := Mf) (t, S.pt q0) a1 hM
  refine a3.congr_of_eventuallyEq ?_
  have c2 : ContinuousAt (fun z : ℝ × RealCoordinateSpace ι => z.2) (t, S.pt q0) := continuousAt_snd
  filter_upwards [c2.eventually j2] with z hz
  obtain ⟨t', y⟩ := z
  have e := psi_eq p (gP (h y)) t'
  rw [hz] at e
  rw [e]; simp [Sym.pt, S.r_ex, Mf]
theorem fl (p : ParabolicData S) : Fl (psi p) S.U := ⟨S.U_open, fun t y hy => contDiffAt_psi p t hy, fun t y hy => by
  obtain ⟨q, hq, rfl⟩ := exP p hy
  rw [psi_eq p hq]; exact S.pt_mem _⟩
theorem fd_aM (T : (ℝ × RealCoordinateSpace ι) →L[ℝ] RealCoordinateSpace ι) (v : RealCoordinateSpace ι) : T (0, v) = (aL T)ᵀ *ᵥ v := by
  have e : ((0 : ℝ), v) = ∑ l, v l • ej l :=
    Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum] using pi_sum v)
  rw [e, map_sum]
  simp only [map_smul]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, spatialJacobian_apply, mul_comm]
theorem jac (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) {q} (hq : q ∈ p.P) (t : ℝ) :
    (aM (psi p) (t, S.pt q))ᵀ * S.D q = S.D (q * S.ex p.A0 t) * D t := by
  refine FlowProjection.mat_ext fun y => ?_
  obtain ⟨Z, hZ, rfl⟩ := FlowProjection.lift p y
  have e : S.r q * Z.1 * S.r (S.ex p.A0 t) = S.r (q * S.ex p.A0 t) * FlowProjection.adA p t Z.1 := by
    have : S.r (S.ex p.A0 t) * S.r (S.ex p.A0 (-t)) = 1 := by
      rw [← map_mul, ← S.toLG.ex_add, add_neg_cancel, S.toLG.ex_zero, map_one]
    simp only [FlowProjection.adA, map_mul, mul_assoc]
    rw [← mul_assoc (S.r (S.ex p.A0 t)), this, one_mul]
  have cur1 := pt_curve (S := S) q Z.2 (γ := fun s => q * S.ex Z s) (s := 0) (by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero]) (cR (L := S.toLG) Z q)
  have cur2 := pt_curve (S := S) (q * S.ex p.A0 t) (FlowProjection.adjointFlow_mem_lieAlgebra p t Z.2) (γ := fun s => q * S.ex Z s * S.ex p.A0 t) (s := 0)
    (by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero]) (by
      have := (cR (L := S.toLG) Z q).mul_const (S.r (S.ex p.A0 t))
      rw [e] at this
      simpa only [map_mul] using this)
  have h0 := (contDiffAt_psi p t (S.pt_mem q)).differentiableAt (by simp)
  have cur3 := h0.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk cur1)
    (by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero])
  have e3 : (psi p ∘ fun s => (t, S.pt (q * S.ex Z s))) = fun s => S.pt (q * S.ex Z s * S.ex p.A0 t) := funext fun s =>
    psi_eq p (mul_mem hq (p.lp_ex Z hZ s)) t
  rw [e3] at cur3
  have h4 := cur3.unique cur2
  rw [FlowProjection.key p t Z hZ, ← FlowProjection.eq_flowMatrix_of_isD p hD] at h4
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h4]
  exact (fd_aM _ _).symm
theorem timeDerivative_psi_eq (p : ParabolicData S) {q} (hq : q ∈ p.P) (t : ℝ) :
    timeDerivative (psi p) (t, S.pt q) = S.D (q * S.ex p.A0 t) *ᵥ p.a := by
  have h0 := (contDiffAt_psi p t (S.pt_mem q)).differentiableAt (by simp)
  refine fd_line h0 ?_
  have cur := pt_curve (S := S) (q * S.ex p.A0 t) p.A0.2 (γ := fun s => q * S.ex p.A0 t * S.ex p.A0 s) (s := 0)
    (by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero]) (cR (L := S.toLG) _ _)
  rw [p.hA, FlowProjection.proj_vecY] at cur
  have e : (fun s : ℝ => psi p ((t, S.pt q) + s • ((1 : ℝ), (0 : RealCoordinateSpace ι)))) = fun s => S.pt (q * S.ex p.A0 t * S.ex p.A0 s) := funext fun s => by
    have := psi_eq p hq (t + s)
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, smul_eq_mul, mul_one]
    rw [this, S.toLG.ex_add, mul_assoc]
  rw [e]; exact cur
end FlowPullbackHomotopy
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowPullbackHomotopy
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ}
theorem complexify_eps (i : ι) : complexify₂ (eps ℝ i) = eps ℂ i := eps_map Complex.ofRealHom i
theorem eps_op (i : ι) (v : ComplexExteriorVector ι) : eps ℂ i *ᵥ v = opL (eps ℝ i) v := by
  rw [exteriorOperator_apply, complexify_eps]
theorem contDiff_exteriorOperator_uncurry : ContDiff ℝ ∞ fun q : MM ι × ComplexExteriorVector ι => opL q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : MM ι × ComplexExteriorVector ι => opL q.1 := by
    have := (opL (ι := ι)).contDiff.comp (contDiff_fst (E := MM ι) (F := ComplexExteriorVector ι) (𝕜 := ℝ) (n := ∞)); exact this
  exact h1.clm_apply contDiff_snd
theorem complexify_io (v : RealCoordinateSpace ι) : complexify₂ (UnitaryBaseChange.EulerPoincareKernelHomotopy.io v) = contr v := by
  have e : ∀ i : ι, (eps ℂ i)ᵀ = complexify₂ (eps ℝ i)ᵀ := fun i => by
    rw [← complexify_eps i]; rfl
  ext P Q
  simp [UnitaryBaseChange.EulerPoincareKernelHomotopy.io, contr, Matrix.sum_apply, e]
theorem contr_op (v : RealCoordinateSpace ι) (w : ComplexExteriorVector ι) : contr v *ᵥ w = opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.io v) w := by rw [exteriorOperator_apply, complexify_io]
theorem io_mul_Lam (b : Matrix ι ι ℝ) (w : RealCoordinateSpace ι) : UnitaryBaseChange.EulerPoincareKernelHomotopy.io w * Lam b = Lam b * UnitaryBaseChange.EulerPoincareKernelHomotopy.io (bᵀ *ᵥ w) := by
  have e : ∀ j, (eps ℝ j)ᵀ * Lam b = Lam b * ∑ i, b j i • (eps ℝ i)ᵀ := fun j => by
    have h := congrArg Matrix.transpose (Lam_eps bᵀ j)
    simpa [Matrix.transpose_mul, Lam_transpose, Matrix.transpose_sum, Matrix.transpose_smul] using h
  simp only [UnitaryBaseChange.EulerPoincareKernelHomotopy.io, Finset.sum_mul, smul_mul_assoc, e, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (bᵀ *ᵥ w) i = ∑ j, w j * b j i := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [this, Finset.sum_smul]
  simp only [smul_smul]
theorem smooth_opL_N {β : RealCoordinateSpace ι → ComplexExteriorVector ι} (hβ : SmU S.U β) : IsLocallySmoothRestriction S.toLG fun x => opL (S.N x) (β (S.pt x)) := by
  have h1 : IsLocallySmoothRestriction S.toLG fun x => β (S.pt x) := S.smooth_pt₂.comp_at fun x => by
    filter_upwards [S.U_open.mem_nhds (S.pt_mem x)] with y hy using hβ y hy
  have := (S.smooth_N.prod h1).comp (f := fun q : MM ι × ComplexExteriorVector ι => opL q.1 q.2) contDiff_exteriorOperator_uncurry
  exact this
theorem exists_chart {cy : G → ComplexExteriorVector ι} (hs : IsLocallySmoothRestriction S.toLG cy) (hk : ∀ k ∈ S.K, ∀ x, opL (Lam (S.adp k)) (cy (x * k)) = cy x) :
    ∃ α, SmU S.U α ∧ ∀ x, cy x = opL (S.N x) (α (S.pt x)) := by
  classical
  let ch : G → ComplexExteriorVector ι := fun x => opL (S.InverseExteriorFrameMatrix x) (cy x)
  have inv : ∀ x x', S.pt x = S.pt x' → ch x = ch x' := fun x x' h => by
    have hm := S.pt_eq h
    have e : x' = x * (x⁻¹ * x') := by group
    simp only [ch]
    conv_rhs => rw [e, S.Ni_mul_right_of_mem_K hm, exteriorOperator_mul, hk _ hm]
  let α : RealCoordinateSpace ι → ComplexExteriorVector ι := fun y => if h : ∃ x, S.pt x = y then ch h.choose else 0
  have e : ∀ x, α (S.pt x) = ch x := fun x => by
    have h : ∃ x', S.pt x' = S.pt x := ⟨x, rfl⟩
    simp only [α]; rw [dif_pos h]; exact inv _ _ h.choose_spec
  have sc : IsLocallySmoothRestriction S.toLG ch := (S.smooth_Ni.prod hs).comp (f := fun q : MM ι × ComplexExteriorVector ι => opL q.1 q.2) contDiff_exteriorOperator_uncurry
  refine ⟨α, fun y hy => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := S.trans y hy
    exact S.descent sc e x
  · rw [e]; simp only [ch]; rw [← exteriorOperator_mul, S.N_mul_inverseExteriorFrameMatrix, exteriorOperator_one]
theorem dR_eq_in_chart {cy : G → ComplexExteriorVector ι} {α : RealCoordinateSpace ι → ComplexExteriorVector ι} (hα : SmU S.U α) (hc : ∀ x, cy x = opL (S.N x) (α (S.pt x))) (x : G) (i : ι) :
    rightLieDerivative₂ S.toLG (S.Y i) cy x = opL (rightLieDerivative₂ S.toLG (S.Y i) S.N x) (α (S.pt x)) +
      opL (S.N x) (∑ l, (S.D x)ᵀ i l • fderiv ℝ α (S.pt x) (Pi.single l 1)) := by
  have hp := S.smooth_pt₂.hR (S.Y i) x
  have h2 : HasDerivAt (fun s => α (S.pt (x * S.ex (S.Y i) s))) (fderiv ℝ α (S.pt x) (rightLieDerivative₂ S.toLG (S.Y i) S.pt x)) 0 :=
    ((hα _ (S.pt_mem x)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hp
      (by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero])
  have hN := S.smooth_N.hR (S.Y i) x
  have h1 : HasDerivAt (fun s => opL (S.N (x * S.ex (S.Y i) s))) (opL (rightLieDerivative₂ S.toLG (S.Y i) S.N x)) 0 :=
    opL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hN
  have h3 := h1.clm_apply h2
  simp only [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero, mul_one] at h3
  have e : (fun s => opL (S.N (x * S.ex (S.Y i) s)) (α (S.pt (x * S.ex (S.Y i) s)))) =
      fun s => cy (x * S.ex (S.Y i) s) := funext fun s => (hc _).symm
  rw [e] at h3
  have e1 : fderiv ℝ α (S.pt x) (rightLieDerivative₂ S.toLG (S.Y i) S.pt x) =
      ∑ l, (S.D x)ᵀ i l • fderiv ℝ α (S.pt x) (Pi.single l 1) := fa _ _
  rw [← e1]
  exact h3.deriv
theorem chart_d {cy : G → ComplexExteriorVector ι} {α : RealCoordinateSpace ι → ComplexExteriorVector ι} (hα : SmU S.U α) (hc : ∀ x, cy x = opL (S.N x) (α (S.pt x))) (x : G) :
    ∑ i, eps ℂ i *ᵥ rightLieDerivative₂ S.toLG (S.Y i) cy x = opL (S.N x) (dfl α (S.pt x)) := by
  have h0 : ∑ i, opL (eps ℝ i) (opL (rightLieDerivative₂ S.toLG (S.Y i) S.N x) (α (S.pt x))) = 0 := by
    have h0 := congrArg (fun M => opL M (α (S.pt x))) (S.sum_eps_N x)
    simp only [exteriorOperator_sum, exteriorOperator_mul] at h0
    rw [h0]; simp
  have s2 : ∑ i, opL (eps ℝ i) (opL (S.N x) (∑ l, (S.D x)ᵀ i l • fderiv ℝ α (S.pt x) (Pi.single l 1))) =
      opL (S.N x) (dfl α (S.pt x)) := alg_eps (S.D x)ᵀ fun l => fderiv ℝ α (S.pt x) (Pi.single l 1)
  rw [← s2, ← add_zero (∑ i, opL (eps ℝ i) (opL (S.N x) _)), ← h0, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [eps_op, dR_eq_in_chart hα hc, map_add, add_comm]
variable {D : ℝ → Matrix ι ι ℝ} {cy : G → ComplexExteriorVector ι} {β : RealCoordinateSpace ι → ComplexExteriorVector ι}
theorem chart_pull (p : ParabolicData S) (hD : p.IsAdjointFlowMatrix D) (hc : ∀ x, cy x = opL (S.N x) (β (S.pt x))) (t : ℝ) (x : G) :
    opL (Lam ((S.adp (p.kk x))ᵀ * (D t)ᵀ * S.adp (p.kk x))) (cy (x * (p.kk x)⁻¹ * S.ex p.A0 t * p.kk x)) =
      opL (S.N x) (FlowPullbackForm (psi p) β (t, S.pt x)) := by
  obtain ⟨hq, hk, hx⟩ := FlowProjection.compactPart_spec p x
  generalize p.kk x = k at hq hk hx ⊢
  have pq : S.pt x = S.pt (x * k⁻¹) := (S.pt_R (inv_mem hk) x).symm
  generalize hqd : x * k⁻¹ = q at hq hx pq ⊢
  have hJ := jac p hD hq t
  have hT := congrArg Matrix.transpose hJ
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at hT
  have dx : S.D x = S.D q * S.adp k := by rw [← S.D_R hk, ← hx]
  have eM : Lam ((S.adp k)ᵀ * (D t)ᵀ * S.adp k) * S.N (q * S.ex p.A0 t * k) = S.N x * Lam (aM (psi p) (t, S.pt q)) := by
    simp only [Sym.N]
    rw [← Lam_mul, ← Lam_mul, S.D_R hk, dx]
    congr 1
    simp only [Matrix.transpose_mul]
    calc (S.adp k)ᵀ * (D t)ᵀ * S.adp k * ((S.adp k)ᵀ * (S.D (q * S.ex p.A0 t))ᵀ)
        = (S.adp k)ᵀ * (D t)ᵀ * (S.adp k * (S.adp k)ᵀ) * (S.D (q * S.ex p.A0 t))ᵀ := by simp only [Matrix.mul_assoc]
      _ = (S.adp k)ᵀ * ((D t)ᵀ * (S.D (q * S.ex p.A0 t))ᵀ) := by rw [S.adjointP_orthogonal' hk]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (S.adp k)ᵀ * ((S.D q)ᵀ * aM (psi p) (t, S.pt q)) := by rw [hT]
      _ = _ := by rw [Matrix.mul_assoc]
  rw [hc, ← exteriorOperator_mul, FlowPullbackForm, ← exteriorOperator_mul, pq, psi_eq p hq, S.pt_R hk, eM]
def vf (p : ParabolicData S) (y : RealCoordinateSpace ι) : RealCoordinateSpace ι := timeDerivative (psi p) (0, y)
def ctr (p : ParabolicData S) (β : RealCoordinateSpace ι → ComplexExteriorVector ι) (y : RealCoordinateSpace ι) : ComplexExteriorVector ι := opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.io (vf p y)) (β y)
theorem vf_pt_eq_mulVec (p : ParabolicData S) (x : G) : vf p (S.pt x) = S.D x *ᵥ p.xi x := by
  obtain ⟨hq, hk, hx⟩ := FlowProjection.compactPart_spec p x
  have pq : S.pt x = S.pt (x * (p.kk x)⁻¹) := (S.pt_R (inv_mem hk) x).symm
  have dx : S.D x = S.D (x * (p.kk x)⁻¹) * S.adp (p.kk x) := by rw [← S.D_R hk, ← hx]
  rw [vf, pq, timeDerivative_psi_eq p hq 0, LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero, mul_one, ParabolicData.xi, Matrix.mulVec_mulVec]
  conv_rhs => rw [dx]
  rw [Matrix.mul_assoc, S.adjointP_orthogonal' hk, Matrix.mul_one]
theorem chart_contr (p : ParabolicData S) (hc : ∀ x, cy x = opL (S.N x) (β (S.pt x))) (x : G) :
    contr (p.xi x) *ᵥ cy x = opL (S.N x) (ctr p β (S.pt x)) := by
  rw [contr_op, hc, ctr, vf_pt_eq_mulVec, ← exteriorOperator_mul, ← exteriorOperator_mul]
  have := io_mul_Lam (S.D x)ᵀ (p.xi x)
  rw [Matrix.transpose_transpose] at this
  exact congrArg (fun M => opL M (β (S.pt x))) this
theorem HT_eq_pullbackForm_ctr (p : ParabolicData S) (t : ℝ) {y} (hy : y ∈ S.U) : HomotopyIntegrand₂ (psi p) β (t, y) = FlowPullbackForm (psi p) (ctr p β) (t, y) := by
  obtain ⟨q, hq, rfl⟩ := exP p hy
  have e : vf p (psi p (t, S.pt q)) = timeDerivative (psi p) (t, S.pt q) := by
    rw [psi_eq p hq, vf, timeDerivative_psi_eq p (mul_mem hq (p.mem t)) 0, timeDerivative_psi_eq p hq t, LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero, mul_one]
  simp only [HomotopyIntegrand₂, FlowPullbackForm, ctr, exteriorOperator_mul]
  rw [e]
theorem pullbackForm_flow_zero (p : ParabolicData S) (hD : p.IsAdjointFlowMatrix D) (h0 : D 0 = 1) {y} (hy : y ∈ S.U) : FlowPullbackForm (psi p) β (0, y) = β y := by
  obtain ⟨q, hq, rfl⟩ := exP p hy
  have h := jac p hD hq 0
  rw [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero, mul_one, h0, Matrix.mul_one] at h
  have u : IsUnit (S.D q).det := Ne.isUnit (S.D_det q)
  have h1 : (aM (psi p) (0, S.pt q))ᵀ = 1 := by
    have := congrArg (· * (S.D q)⁻¹) h
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u] using this
  have h2 : aM (psi p) (0, S.pt q) = 1 := by simpa using congrArg Matrix.transpose h1
  have h3 := psi_eq p hq 0
  rw [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero, mul_one] at h3
  rw [FlowPullbackForm, h2, Lam_one, exteriorOperator_one, h3]
end FlowPullbackHomotopy
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LineAverageCartanFormula
open FlowPullbackHomotopy
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {S : Sym G A ι κ}
theorem intervalIntegral_eq_integral_restrict_compact (w : ℝ → ℝ) (hw : Continuous w) (R : ℝ) : ∃ (σ : ℝ) (Kc : Set ℝ) (B : ℝ → ComplexExteriorVector ι →L[ℝ] ComplexExteriorVector ι),
    IsCompact Kc ∧ Continuous B ∧ HasCompactSupport B ∧
    ∀ f : ℝ → ComplexExteriorVector ι, ∫ s in (0 : ℝ)..R, (w s : ℂ) • f s = σ • ∫ s, B s (f s) ∂(volume.restrict Kc) := by
  obtain ⟨σ, Kc, hK, hi⟩ := iv (ι := ι) R
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let b : ContDiffBump (0 : ℝ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  have hb : ∀ s ∈ Kc, b s = 1 := fun s hs => b.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (by simp only [b]; linarith [le_abs_self r]) (hr hs))
  refine ⟨σ, Kc, fun s => (b s * w s) • ContinuousLinearMap.id ℝ (ComplexExteriorVector ι), hK,
    (b.continuous.mul hw).smul continuous_const, ?_, fun f => ?_⟩
  · refine HasCompactSupport.intro b.hasCompactSupport fun s hs => ?_
    change (b s * w s) • _ = 0
    rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
    exact zero_smul ℝ (ContinuousLinearMap.id ℝ (ComplexExteriorVector ι))
  · rw [hi]
    congr 1
    refine setIntegral_congr_fun hK.measurableSet fun s hs => ?_
    simp only [hb s hs, one_mul, _root_.smul_apply, ContinuousLinearMap.id_apply]
    funext P
    simp
variable {φ : G → ComplexExteriorVector ι}
theorem smooth_integral_leftFlow (h : IsLocallySmoothRestriction S.toLG φ) (Z : S.g) (w : ℝ → ℝ) (hw : Continuous w) (R : ℝ) :
    IsLocallySmoothRestriction S.toLG fun x => ∫ s in (0 : ℝ)..R, (w s : ℂ) • φ (S.ex Z s * x) := by
  obtain ⟨σ, Kc, B, hK, cB, sB, hi⟩ := intervalIntegral_eq_integral_restrict_compact (ι := ι) w hw R
  have : IsLocallyFiniteMeasure (volume.restrict Kc : Measure ℝ) := inferInstance
  have h1 := h.par (volume.restrict Kc) cB sB (S.toLG.ex_cont Z) (g' := fun _ => 1) continuous_const
  simp only [mul_one] at h1
  simp only [hi]
  exact (smooth_const_lieGroup σ).smul h1
theorem rightDeriv_integral_leftFlow (h : IsLocallySmoothRestriction S.toLG φ) (Z X : S.g) (w : ℝ → ℝ) (hw : Continuous w) (R : ℝ) (x : G) :
    rightLieDerivative₂ S.toLG X (fun x => ∫ s in (0 : ℝ)..R, (w s : ℂ) • φ (S.ex Z s * x)) x =
      ∫ s in (0 : ℝ)..R, (w s : ℂ) • rightLieDerivative₂ S.toLG X φ (S.ex Z s * x) := by
  obtain ⟨σ, Kc, B, hK, cB, sB, hi⟩ := intervalIntegral_eq_integral_restrict_compact (ι := ι) w hw R
  have h1 := h.par (volume.restrict Kc) cB sB (S.toLG.ex_cont Z) (g' := fun _ => 1) continuous_const
  have h2 := h.par_R (volume.restrict Kc) cB sB (S.toLG.ex_cont Z) (g' := fun _ => 1) continuous_const X x
  simp only [mul_one] at h1 h2
  simp only [hi]
  have h3 := (h1.hR X x).const_smul σ
  refine h3.deriv.trans ?_
  rw [h2]
  congr 1
  refine integral_congr_ae (.of_forall fun s => ?_)
  simp only [dR_mul_left]
end LineAverageCartanFormula
end LocallySymmetricDeRham
end
end
