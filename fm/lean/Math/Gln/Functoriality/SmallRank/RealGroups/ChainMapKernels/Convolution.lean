import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Smoothing
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.RingValuedConvolution
open UnitaryBaseChange
open scoped Pointwise
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (μ : Measure G) {L : LG G A}
def cw (f g : G → R) (x : G) : R := ∫ y, f (x * y) * g y⁻¹ ∂μ
variable {μ} {f g h : G → R}
theorem cl (c : HasCompactSupport f) (x) : HasCompactSupport fun y => f (x * y) :=
  c.comp_homeomorph (Homeomorph.mulLeft x)
theorem ci (c : HasCompactSupport g) : HasCompactSupport fun y => g y⁻¹ := c.comp_homeomorph (Homeomorph.inv G)
abbrev mL (R : Type) [NormedRing R] [NormedAlgebra ℝ R] := ContinuousLinearMap.mul ℝ R
theorem b1c (b : IsLocallySmoothRestriction L g) (c : R) : Continuous fun y => (mL R).flip (c * g y⁻¹) :=
  (mL R).flip.continuous.comp (b.inv.cm c).cont
theorem b1s (cg : HasCompactSupport g) (c : R) : HasCompactSupport fun y => (mL R).flip (c * g y⁻¹) :=
  (ci cg).comp_left (g := fun v => (mL R).flip (c * v)) (by simp)
theorem b2c (a : IsLocallySmoothRestriction L f) (c : R) (x) : Continuous fun y => mL R (f (x * y) * c) :=
  (mL R).continuous.comp ((a.shL x).mc c).cont
theorem b2s (cf : HasCompactSupport f) (c : R) (x) : HasCompactSupport fun y => mL R (f (x * y) * c) :=
  (cl cf x).comp_left (g := fun v => mL R (v * c)) (by simp)
variable [μ.IsHaarMeasure]
theorem integrable_mul_translate_inv (a : IsLocallySmoothRestriction L f) (b : IsLocallySmoothRestriction L g) (c : HasCompactSupport f) (x) : Integrable (fun y => f (x * y) * g y⁻¹) μ :=
  c_int ((a.shL x).mul b.inv).cont (cl c x).mul_right
theorem integrable_convolution_integrand (a : IsLocallySmoothRestriction L f) (b : IsLocallySmoothRestriction L g) (c : HasCompactSupport g) (x) : Integrable (fun y => f (x * y) * g y⁻¹) μ :=
  c_int ((a.shL x).mul b.inv).cont (ci c).mul_left
theorem smooth_cw (a : IsLocallySmoothRestriction L f) (b : IsLocallySmoothRestriction L g) (cg : HasCompactSupport g) : IsLocallySmoothRestriction L (cw μ f g) := by
  show IsLocallySmoothRestriction L fun x => ∫ y, f (x * y) * g y⁻¹ ∂μ
  simpa [mL] using a.par μ (b1c b 1) (b1s cg 1) (continuous_const (y := 1)) continuous_id
theorem hasCompactSupport_cw (cf : HasCompactSupport f) (cg : HasCompactSupport g) : HasCompactSupport (cw μ f g) := by
  refine HasCompactSupport.intro (cf.isCompact.mul cg.isCompact) fun x hx => ?_
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  by_contra c
  exact hx ⟨x * y, subset_tsupport _ (left_ne_zero_of_mul c), y⁻¹, subset_tsupport _ (right_ne_zero_of_mul c), by simp⟩
theorem integral_convolution_shift (x g₀ : G) : ∫ y, f (x * g₀ * y) * g y⁻¹ ∂μ = ∫ y, f (x * y) * g (y⁻¹ * g₀) ∂μ := by
  rw [← integral_mul_left_eq_self (fun y => f (x * y) * g (y⁻¹ * g₀)) g₀]; simp [mul_assoc]
theorem dL_convolution (a : IsLocallySmoothRestriction L f) (b : IsLocallySmoothRestriction L g) (cg : HasCompactSupport g) (Z x) :
    dL L Z (cw μ f g) x = cw μ (dL L Z f) g x := by
  show dL L Z (fun x => ∫ y, f (x * y) * g y⁻¹ ∂μ) x = _
  simpa [mL, dL_mul_right, cw] using a.par_L μ (b1c b 1) (b1s cg 1) (continuous_const (y := 1)) continuous_id Z x
theorem dR_convolution (a : IsLocallySmoothRestriction L f) (b : IsLocallySmoothRestriction L g) (cf : HasCompactSupport f) (Z x) :
    rightLieDerivative₂ L Z (cw μ f g) x = cw μ f (rightLieDerivative₂ L Z g) x := by
  have := b.par_R μ (b2c a 1 x) (b2s cf 1 x) continuous_inv (continuous_const (y := 1)) Z 1
  simpa [mL, rightLieDerivative₂, cw, integral_convolution_shift] using this
theorem convolution_dR_mul_eq_convolution_mul_dL [μ.IsMulRightInvariant] (a : IsLocallySmoothRestriction L f) (b : IsLocallySmoothRestriction L g) (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (Z) (c : R) (x) : cw μ (fun y => rightLieDerivative₂ L Z f y * c) g x = cw μ f (fun y => c * dL L Z g y) x := by
  have a1 := a.par_R μ (b1c b c) (b1s cg c) (continuous_const_mul x) (continuous_const (y := 1)) Z 1
  have b1 := b.par_R μ (b2c a c x) (b2s cf c x) (continuous_const (y := 1)) continuous_inv Z 1
  have e : ∀ w, ∫ y, (mL R).flip (c * g y⁻¹) (f (x * y * w * 1)) ∂μ = ∫ y, mL R (f (x * y) * c) (g (1 * w * y⁻¹)) ∂μ :=
    fun w => by rw [← integral_mul_right_eq_self (fun y => mL R (f (x * y) * c) (g (1 * w * y⁻¹))) w]; simp [mL, mul_assoc]
  simp only [e] at a1
  simpa [mL, rightLieDerivative₂, dL, mul_assoc, cw] using a1.symm.trans b1
theorem convolution_const_mul_left (a : IsLocallySmoothRestriction L f) (b : IsLocallySmoothRestriction L g) (cf : HasCompactSupport f) (c : R) (x) :
    cw μ (fun y => c * f y) g x = c * cw μ f g x := by
  simp only [cw, mul_assoc]; exact int_cm (integrable_mul_translate_inv a b cf x) c
theorem convolution_mul_const_right (a : IsLocallySmoothRestriction L f) (b : IsLocallySmoothRestriction L g) (cf : HasCompactSupport f) (c : R) (x) :
    cw μ f (fun y => g y * c) x = cw μ f g x * c := by
  simp only [cw, ← mul_assoc]; exact int_mc (integrable_mul_translate_inv a b cf x) c
theorem convolution_add_left {f' : G → R} (a : IsLocallySmoothRestriction L f) (a' : IsLocallySmoothRestriction L f') (b : IsLocallySmoothRestriction L g) (cg : HasCompactSupport g) (x) :
    cw μ (fun y => f y + f' y) g x = cw μ f g x + cw μ f' g x := by
  simp only [cw, add_mul]; exact integral_add (integrable_convolution_integrand a b cg x) (integrable_convolution_integrand a' b cg x)
theorem convolution_add_right {g' : G → R} (a : IsLocallySmoothRestriction L f) (b : IsLocallySmoothRestriction L g) (b' : IsLocallySmoothRestriction L g') (cf : HasCompactSupport f) (x) :
    cw μ f (fun y => g y + g' y) x = cw μ f g x + cw μ f g' x := by
  simp only [cw, mul_add]; exact integral_add (integrable_mul_translate_inv a b cf x) (integrable_mul_translate_inv a b' cf x)
theorem convolution_sum_left₂ {I : Type} (s : Finset I) {F : I → G → R} (a : ∀ i, IsLocallySmoothRestriction L (F i)) (b : IsLocallySmoothRestriction L g) (cg : HasCompactSupport g) (x) :
    cw μ (fun y => ∑ i ∈ s, F i y) g x = ∑ i ∈ s, cw μ (F i) g x := by
  simp only [cw, Finset.sum_mul]; exact integral_finsetSum _ fun i _ => integrable_convolution_integrand (a i) b cg x
theorem convolution_sum_right₂ {I : Type} (s : Finset I) {F : I → G → R} (a : IsLocallySmoothRestriction L f) (b : ∀ i, IsLocallySmoothRestriction L (F i)) (cf : HasCompactSupport f) (x) :
    cw μ f (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, cw μ f (F i) x := by
  simp only [cw, Finset.mul_sum]; exact integral_finsetSum _ fun i _ => integrable_mul_translate_inv a (b i) cf x
theorem cw_assoc (a : IsLocallySmoothRestriction L f) (b : IsLocallySmoothRestriction L g) (c : IsLocallySmoothRestriction L h) (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (ch : HasCompactSupport h) (x) : cw μ (cw μ f g) h x = cw μ f (cw μ g h) x := by
  have e1 : ∀ y, cw μ f g (x * y) * h y⁻¹ = ∫ u, f (x * u) * g (u⁻¹ * y) * h y⁻¹ ∂μ := fun y => by
    rw [cw, ← integral_mul_left_eq_self (fun u => f (x * u) * g (u⁻¹ * y) * h y⁻¹) y,
      ← int_mc (integrable_mul_translate_inv a b cf _)]
    simp [mul_assoc]
  have e2 : ∀ u, f (x * u) * cw μ g h u⁻¹ = ∫ y, f (x * u) * g (u⁻¹ * y) * h y⁻¹ ∂μ := fun u => by
    rw [cw, ← int_cm (integrable_mul_translate_inv b c cg _)]; simp [mul_assoc]
  simp only [cw] at e1 e2 ⊢
  simp only [e1, e2]
  refine integral_integral_swap_of_hasCompactSupport (f := fun y u => f (x * u) * g (u⁻¹ * y) * h y⁻¹) ?_ ?_
  · have c1 := a.cont; have c2 := b.cont; have c3 := c.cont
    exact ((c1.comp (continuous_const.mul continuous_snd)).mul
      (c2.comp (continuous_snd.inv.mul continuous_fst))).mul (c3.comp continuous_fst.inv)
  · have k1 : IsCompact ((fun u => x⁻¹ * u) '' tsupport f) := cf.isCompact.image (by fun_prop)
    refine HasCompactSupport.intro ((k1.mul cg.isCompact).prod k1) fun p hp => ?_
    by_contra c'
    have n1 := left_ne_zero_of_mul c'
    have m1 : p.2 ∈ (fun u => x⁻¹ * u) '' tsupport f := ⟨x * p.2, subset_tsupport _ (left_ne_zero_of_mul n1), by simp⟩
    exact hp ⟨⟨p.2, m1, p.2⁻¹ * p.1, subset_tsupport _ (right_ne_zero_of_mul n1), by simp⟩, m1⟩
end TwistedTraceFormula.RingValuedConvolution
end
end
section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.HermitianMatrixLog
variable {N : ℕ}
def matrixLog₂ (P : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := CFC.log P
theorem mlog_hermitian (P : Matrix (Fin N) (Fin N) ℂ) : (matrixLog₂ P)ᴴ = matrixLog₂ P :=
  (IsSelfAdjoint.log (a := P) : IsSelfAdjoint (CFC.log P))
theorem continuousOn_matrixLog : ContinuousOn (matrixLog₂ (N := N)) {P | Pᴴ = P ∧ IsUnit P} := by
  have h := CFC.continuousOn_log (A := Matrix (Fin N) (Fin N) ℂ)
  exact h
theorem exp_matrixLog_of_posDef {P : Matrix (Fin N) (Fin N) ℂ} (h : P.PosDef) : NormedSpace.exp (matrixLog₂ P) = P :=
  CFC.exp_log P h.isStrictlyPositive
theorem matrixLog_exp_of_hermitian {A : Matrix (Fin N) (Fin N) ℂ} (h : Aᴴ = A) : matrixLog₂ (NormedSpace.exp A) = A :=
  CFC.log_exp A h
end TwistedTraceFormula.ChainKernelAnalysis.HermitianMatrixLog
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.RingValuedConvolution
open UnitaryBaseChange
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ}
abbrev LL (N : ℕ) := (SymmetricComplexGL N).toLG
section ent
variable {X Y : Type} [Fintype X] [Fintype Y]
def enC (P : X) (Q : Y) : Matrix X Y ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ P Q)
def ofC : (X → Y → ℂ) →L[ℝ] Matrix X Y ℂ := LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
theorem smM {k : GC N → Matrix X Y ℂ} (h : SmK k) : IsLocallySmoothRestriction (LL N) k := by
  have e : ∀ P Q, IsLocallySmoothRestriction (LL N) fun x => k x P Q := fun P Q x => h P Q x
  exact (IsLocallySmoothRestriction.pi (φ := fun x P Q => k x P Q) fun P => IsLocallySmoothRestriction.pi fun Q => e P Q).comp ofC.contDiff
theorem smK {k : GC N → Matrix X Y ℂ} (h : IsLocallySmoothRestriction (LL N) k) : SmK k := fun P Q x => (h.comp (enC P Q).contDiff) x
theorem hdE {f : ℝ → Matrix X Y ℂ} {v t} (h : HasDerivAt f v t) (P Q) : HasDerivAt (fun t => f t P Q) (v P Q) t :=
  (enC P Q).hasFDerivAt.comp_hasDerivAt t h
theorem dLm_eq {k : GC N → Matrix X Y ℂ} (h : IsLocallySmoothRestriction (LL N) k) (Z x) : entrywiseLeftDeriv Z k x = dL (LL N) Z k x := by
  ext P Q; exact (hdE (h.hL Z x) P Q).deriv
theorem dRm_eq {k : GC N → Matrix X Y ℂ} (h : IsLocallySmoothRestriction (LL N) k) (Z x) : dRm Z k x = rightLieDerivative₂ (LL N) Z k x := by
  ext P Q; exact (hdE (h.hR Z x) P Q).deriv
end ent
theorem _root_.TwistedTraceFormula.Ker.s {k : GC N → CochainMatrix N δ} (h : Ker w k) : IsLocallySmoothRestriction (LL N) k := smM h.sm
variable (μ : Measure (GC N)) [μ.IsHaarMeasure]
variable {A B : GC N → CochainMatrix N δ}
theorem convK_apply_eq_cw (a : IsLocallySmoothRestriction (LL N) A) (b : IsLocallySmoothRestriction (LL N) B) (c : HasCompactSupport A) (x) : kernelConvolution₂ μ A B x = cw μ A B x := by
  have i : IsIntegrableFunction (fun y => A y * B (y⁻¹ * x)) μ :=
    c_int (a.cont.mul (b.cont.comp (continuous_inv.mul continuous_const))) c.mul_right
  have e : cw μ A B x = ∫ y, A y * B (y⁻¹ * x) ∂μ := by
    rw [← integral_mul_left_eq_self (fun y => A y * B (y⁻¹ * x)) x]; simp [cw]
  rw [e]; ext P Q
  exact (enC P Q).integral_comp_comm i
theorem convK_eq_cw (a : IsLocallySmoothRestriction (LL N) A) (b : IsLocallySmoothRestriction (LL N) B) (c : HasCompactSupport A) : kernelConvolution₂ μ A B = cw μ A B :=
  funext (convK_apply_eq_cw μ a b c)
theorem ker_conv (a : Ker w A) (b : Ker w B) : Ker w (kernelConvolution₂ μ A B) := by
  rw [convK_eq_cw μ a.s b.s a.cs]
  refine ⟨smK (smooth_cw a.s b.s b.cs), hasCompactSupport_cw a.cs b.cs, fun g hg x => ?_, fun g hg x => ?_⟩
  · simp only [cw, mul_assoc g, a.eqL g hg, mul_assoc (kA w g)]; exact int_cm (integrable_mul_translate_inv a.s b.s a.cs x) _
  · simp only [cw, integral_convolution_shift, b.eqR g hg, ← mul_assoc]; exact int_mc (integrable_mul_translate_inv a.s b.s a.cs x) _
theorem conv_deg {m n : ℕ} (a : ∀ x P Q, A x P Q ≠ 0 → Q.1.card = P.1.card + m)
    (b : ∀ x P Q, B x P Q ≠ 0 → Q.1.card = P.1.card + n) (x P Q) (h : kernelConvolution₂ μ A B x P Q ≠ 0) :
    Q.1.card = P.1.card + m + n := by
  by_contra c
  refine h (integral_eq_zero_of_ae (.of_forall fun y => Finset.sum_eq_zero fun T _ => ?_))
  by_contra e
  have e1 := a _ _ _ (left_ne_zero_of_mul e)
  have e2 := b _ _ _ (right_ne_zero_of_mul e)
  exact c (by omega)
theorem card_eq_add_zero_of_deg0 {A : GC N → CochainMatrix N δ} (h : Deg0 A) : ∀ x P Q, A x P Q ≠ 0 → Q.1.card = P.1.card + 0 := h
theorem deg0_convK (a : Deg0 A) (b : Deg0 B) : Deg0 (kernelConvolution₂ μ A B) := conv_deg (m := 0) (n := 0) μ a b
theorem deg1_convK_of_deg0_of_deg1 (a : Deg0 A) (b : LowersDegreeByOne B) : LowersDegreeByOne (kernelConvolution₂ μ A B) := conv_deg (m := 0) (n := 1) μ a b
theorem deg1_convK_of_deg1_of_deg0 (a : LowersDegreeByOne A) (b : Deg0 B) : LowersDegreeByOne (kernelConvolution₂ μ A B) := conv_deg (m := 1) (n := 0) μ a b
theorem conv_assoc {C : GC N → CochainMatrix N δ} (a : Ker w A) (b : Ker w B) (c : Ker w C) :
    kernelConvolution₂ μ (kernelConvolution₂ μ A B) C = kernelConvolution₂ μ A (kernelConvolution₂ μ B C) := by
  have k1 := ker_conv μ a b; have k2 := ker_conv μ b c
  rw [convK_eq_cw μ k1.s c.s k1.cs, convK_eq_cw μ a.s k2.s a.cs, convK_eq_cw μ a.s b.s a.cs, convK_eq_cw μ b.s c.s b.cs]
  exact funext (cw_assoc a.s b.s c.s a.cs b.cs c.cs)
end TwistedTraceFormula.RingValuedConvolution
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.RingValuedConvolution
open UnitaryBaseChange
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
def DLk (k : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := ∑ i, ((-e1 i : CochainMatrix N δ) * dL (LL N) ((SymmetricComplexGL N).Y i) k x + eW w i * k x)
def DRk (k : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := ∑ i, (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) k x * (-e1 i : CochainMatrix N δ) + k x * eW w i)
variable {w} {A B : GC N → CochainMatrix N δ}
theorem DLk_eq_sum : DLk w A = fun y => ∑ i, ((-e1 i : CochainMatrix N δ) * dL (LL N) ((SymmetricComplexGL N).Y i) A y + eW w i * A y) := rfl
theorem DRk_eq_sum : DRk w A = fun y => ∑ i, (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) A y * (-e1 i : CochainMatrix N δ) + A y * eW w i) := rfl
theorem dK_eq_DLk_sub_smul_DRk (h : IsLocallySmoothRestriction (LL N) A) (e x) : dK w e A x = DLk w A x - (-1 : ℂ) ^ e • DRk w A x := by
  simp only [dK, DLk, DRk, dLm_eq h, dRm_eq h, Finset.smul_sum, ← Finset.sum_sub_distrib, neg_mul, mul_neg]
theorem dK1 (h : IsLocallySmoothRestriction (LL N) A) (x) : dK w 1 A x = DLk w A x + DRk w A x := by rw [dK_eq_DLk_sub_smul_DRk h]; simp
theorem smooth_DLk (h : IsLocallySmoothRestriction (LL N) A) : IsLocallySmoothRestriction (LL N) (DLk w A) :=
  IsLocallySmoothRestriction.sum _ fun i => ((h.dL _).cm _).add (h.cm _)
theorem smooth_DRk (h : IsLocallySmoothRestriction (LL N) A) : IsLocallySmoothRestriction (LL N) (DRk w A) :=
  IsLocallySmoothRestriction.sum _ fun i => ((h.smooth_rightLieDerivative _).mc _).add (h.mc _)
theorem hasCompactSupport_DLk (c : HasCompactSupport A) : HasCompactSupport (DLk w A) := by
  refine HasCompactSupport.intro c.isCompact fun x hx => ?_
  have h0 := notMem_tsupport_iff_eventuallyEq.1 hx
  simp [DLk, dL_eq_zero_of_eventually_eq_zero h0, h0.self_of_nhds]
theorem hasCompactSupport_DRk (c : HasCompactSupport A) : HasCompactSupport (DRk w A) := by
  refine HasCompactSupport.intro c.isCompact fun x hx => ?_
  have h0 := notMem_tsupport_iff_eventuallyEq.1 hx
  simp [DRk, dR_eq_zero_of_eventually_eq_zero h0, h0.self_of_nhds]
theorem dK_one_eq_DLk_add_DRk (h : IsLocallySmoothRestriction (LL N) A) : dK w 1 A = fun x => DLk w A x + DRk w A x := funext (dK1 h)
theorem smooth_dK_one (h : IsLocallySmoothRestriction (LL N) A) : IsLocallySmoothRestriction (LL N) (dK w 1 A) := by rw [dK_one_eq_DLk_add_DRk h]; exact (smooth_DLk h).add (smooth_DRk h)
theorem hasCompactSupport_dK_one (h : IsLocallySmoothRestriction (LL N) A) (c : HasCompactSupport A) : HasCompactSupport (dK w 1 A) := by
  rw [dK_one_eq_DLk_add_DRk h]; exact (hasCompactSupport_DLk c).add (hasCompactSupport_DRk c)
variable (μ : Measure (GC N)) [μ.IsHaarMeasure]
theorem DLk_convolution (a : IsLocallySmoothRestriction (LL N) A) (b : IsLocallySmoothRestriction (LL N) B) (ca : HasCompactSupport A) (cb : HasCompactSupport B) (x) :
    DLk w (cw μ A B) x = cw μ (DLk w A) B x := by
  rw [DLk_eq_sum (A := A), convolution_sum_left₂ _ (fun i => ((a.dL _).cm _).add (a.cm _)) b cb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [convolution_add_left ((a.dL _).cm _) (a.cm _) b cb, convolution_const_mul_left (a.dL _) b (cs_L ca _), convolution_const_mul_left a b ca, dL_convolution a b cb]
theorem DRk_convolution (a : IsLocallySmoothRestriction (LL N) A) (b : IsLocallySmoothRestriction (LL N) B) (ca : HasCompactSupport A) (cb : HasCompactSupport B) (x) :
    DRk w (cw μ A B) x = cw μ A (DRk w B) x := by
  rw [DRk_eq_sum (A := B), convolution_sum_right₂ _ a (fun i => ((b.smooth_rightLieDerivative _).mc _).add (b.mc _)) ca]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [convolution_add_right a ((b.smooth_rightLieDerivative _).mc _) (b.mc _) ca, convolution_mul_const_right a (b.smooth_rightLieDerivative _) ca, convolution_mul_const_right a b ca, dR_convolution a b ca]
theorem cross [μ.IsMulRightInvariant] (a : IsLocallySmoothRestriction (LL N) A) (b : IsLocallySmoothRestriction (LL N) B) (ca : HasCompactSupport A)
    (cb : HasCompactSupport B) (x) : cw μ (DRk w A) B x = cw μ A (DLk w B) x := by
  rw [DRk_eq_sum (A := A), DLk_eq_sum (A := B), convolution_sum_left₂ _ (fun i => ((a.smooth_rightLieDerivative _).mc _).add (a.mc _)) b cb,
    convolution_sum_right₂ _ a (fun i => ((b.dL _).cm _).add (b.cm _)) ca]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [convolution_add_left ((a.smooth_rightLieDerivative _).mc _) (a.mc _) b cb, convolution_add_right a ((b.dL _).cm _) (b.cm _) ca, convolution_dR_mul_eq_convolution_mul_dL a b ca cb]
  simp only [cw, mul_assoc]
theorem chain_eq (h : Chain w A) : DLk w A = DRk w A := funext fun x => by
  have := h.2.2 x
  rw [dK_eq_DLk_sub_smul_DRk h.1.s] at this
  simpa [sub_eq_zero] using this
variable [μ.IsMulRightInvariant]
theorem chain_conv (a : Chain w A) (b : Chain w B) : Chain w (kernelConvolution₂ μ A B) := by
  refine ⟨ker_conv μ a.1 b.1, deg0_convK μ a.2.1 b.2.1, fun x => ?_⟩
  have sa := a.1.s; have sb := b.1.s; have ca := a.1.cs; have cb := b.1.cs
  rw [convK_eq_cw μ sa sb ca, dK_eq_DLk_sub_smul_DRk (smooth_cw sa sb cb), DLk_convolution μ sa sb ca cb, DRk_convolution μ sa sb ca cb, chain_eq a,
    cross μ sa sb ca cb, chain_eq b]
  simp
theorem convK_dK_one_right (a : Chain w A) {h : GC N → CochainMatrix N δ} (b : Ker w h) (x) : kernelConvolution₂ μ A (dK w 1 h) x = dK w 1 (kernelConvolution₂ μ A h) x := by
  have sa := a.1.s; have sb := b.s; have ca := a.1.cs; have cb := b.cs
  rw [convK_apply_eq_cw μ sa (smooth_dK_one sb) ca, convK_eq_cw μ sa sb ca, dK1 (smooth_cw sa sb cb), dK_one_eq_DLk_add_DRk sb,
    convolution_add_right sa (smooth_DLk sb) (smooth_DRk sb) ca, DLk_convolution μ sa sb ca cb, DRk_convolution μ sa sb ca cb, chain_eq a, cross μ sa sb ca cb]
theorem convK_dK_one_left (a : Chain w A) {h : GC N → CochainMatrix N δ} (b : Ker w h) (x) : kernelConvolution₂ μ (dK w 1 h) A x = dK w 1 (kernelConvolution₂ μ h A) x := by
  have sa := a.1.s; have sb := b.s; have ca := a.1.cs; have cb := b.cs
  rw [convK_apply_eq_cw μ (smooth_dK_one sb) sa (hasCompactSupport_dK_one sb cb), convK_eq_cw μ sb sa cb, dK1 (smooth_cw sb sa ca), dK_one_eq_DLk_add_DRk sb,
    convolution_add_left (smooth_DLk sb) (smooth_DRk sb) sa ca, DLk_convolution μ sb sa cb ca, DRk_convolution μ sb sa cb ca, ← chain_eq a, cross μ sb sa cb ca]
end TwistedTraceFormula.RingValuedConvolution
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.RingValuedConvolution
open UnitaryBaseChange
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {μ : Measure (GC N)}
  {Φ : GC N → Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℝ}
theorem finset_sum_kronecker {X Y Z U T : Type} (s : Finset T) (f : T → Matrix X Y ℂ) (B : Matrix Z U ℂ) :
    (∑ t ∈ s, f t) ⊗ₖ B = ∑ t ∈ s, f t ⊗ₖ B := by
  ext p q; simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
theorem sub_kronecker₂ {X Y Z U : Type} (a b : Matrix X Y ℂ) (B : Matrix Z U ℂ) : (a - b) ⊗ₖ B = a ⊗ₖ B - b ⊗ₖ B := by
  ext p q; simp [kroneckerMap_apply, sub_mul]
theorem tW_apply₂ (x : GC N) (p q : CochainIndex N δ) : tW w Φ x p q = ((Φ x p.1 q.1 : ℝ) : ℂ) * w.W x p.2 q.2 := rfl
theorem mapM (M M' : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℝ) :
    (M * M').map Complex.ofReal = M.map Complex.ofReal * M'.map Complex.ofReal := Matrix.map_mul (f := Complex.ofRealHom)
theorem ker_tW (h : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) : Ker w (tW w Φ) := by
  have hs : IsLocallySmoothRestriction (LL N) Φ := h.eulerPoincareKernel_smooth
  refine ⟨fun p q x => ?_, HasCompactSupport.intro h.cs'.isCompact fun x hx => ?_, fun g hg x => ?_, fun g hg x => ?_⟩
  · have e2 : IsLocallySmoothRestriction (LL N) fun x => w.W x p.2 q.2 := fun x => w.sm p.2 q.2 x
    exact ((hs.ent p.1 q.1).comp Complex.ofRealCLM.contDiff |>.mul e2) x
  · simp [tW, image_eq_zero_of_notMem_tsupport hx]
  · simp only [tW, kA, h.eqL g hg, mapM, map_mul, mul_kronecker_mul]
  · simp only [tW, kA, h.eqR g hg, mapM, map_mul, mul_kronecker_mul]
theorem deg0_tW (h : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) : Deg0 (tW w Φ) := fun x P Q hPQ => by
  by_contra c
  exact hPQ (by rw [tW_apply₂, h.deg x P.1 Q.1 (Ne.symm c)]; simp)
theorem entrywiseLeftDeriv_tW (h : IsLocallySmoothRestriction (LL N) Φ) (Z x) : entrywiseLeftDeriv Z (tW w Φ) x =
    (dL (LL N) Z Φ x).map Complex.ofReal ⊗ₖ w.W x + (Φ x).map Complex.ofReal ⊗ₖ (w.dW Z * w.W x) := by
  ext p q
  have d1 : HasDerivAt (fun t => ((Φ ((SymmetricComplexGL N).ex Z t * x) p.1 q.1 : ℝ) : ℂ)) ((dL (LL N) Z Φ x p.1 q.1 : ℝ) : ℂ) 0 :=
    (hasDerivAt_ent (h.hL Z x) p.1 q.1).ofReal_comp
  have d2 : HasDerivAt (fun t => w.W ((SymmetricComplexGL N).ex Z t * x) p.2 q.2) ((w.dW Z * w.W x) p.2 q.2) 0 := by
    simp only [map_mul, mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (w.hasDerivAtCoefficient Z _ c).mul_const _
  have := (d1.mul d2).deriv
  simp only [LG.ex_zero, one_mul] at this
  exact this
theorem dRm_tW (h : IsLocallySmoothRestriction (LL N) Φ) (Z x) : dRm Z (tW w Φ) x =
    (rightLieDerivative₂ (LL N) Z Φ x).map Complex.ofReal ⊗ₖ w.W x + (Φ x).map Complex.ofReal ⊗ₖ (w.W x * w.dW Z) := by
  ext p q
  have d1 : HasDerivAt (fun t => ((Φ (x * (SymmetricComplexGL N).ex Z t) p.1 q.1 : ℝ) : ℂ)) ((rightLieDerivative₂ (LL N) Z Φ x p.1 q.1 : ℝ) : ℂ) 0 :=
    (hasDerivAt_ent (h.hR Z x) p.1 q.1).ofReal_comp
  have d2 : HasDerivAt (fun t => w.W (x * (SymmetricComplexGL N).ex Z t) p.2 q.2) ((w.W x * w.dW Z) p.2 q.2) 0 := by
    simp only [map_mul, mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (w.hasDerivAtCoefficient Z c _).const_mul _
  have := (d1.mul d2).deriv
  simp only [LG.ex_zero, mul_one] at this
  exact this
theorem dK_zero_tW_eq_zero (h : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) (x) : dK w 0 (tW w Φ) x = 0 := by
  have hs : IsLocallySmoothRestriction (LL N) Φ := h.eulerPoincareKernel_smooth
  let f := (Complex.ofRealHom.mapMatrix : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℝ →+* _)
  have ep : ∀ i, eps ℂ i = f (eps ℝ i) := fun i => (eps_map Complex.ofRealHom i).symm
  have ch : ∑ i, eps ℝ i * dL (LL N) ((SymmetricComplexGL N).Y i) Φ x = ∑ i, rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) Φ x * eps ℝ i := by
    simpa only [of_deriv_left_translate_eq_dL hs, of_deriv_right_translate_eq_dR hs] using h.chain x
  have ch' := congrArg f ch
  simp only [map_sum, map_mul, ← ep] at ch'
  have t : ∀ i, ((-(e1 i * entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) (tW w Φ) x) + eW w i * tW w Φ x) - (-1 : ℂ) ^ 0 •
      (-(dRm ((SymmetricComplexGL N).Y i) (tW w Φ) x * e1 i) + tW w Φ x * eW w i)) =
      (f (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) Φ x) * eps ℂ i - eps ℂ i * f (dL (LL N) ((SymmetricComplexGL N).Y i) Φ x)) ⊗ₖ w.W x := fun i => by
    have a1 : ∀ M : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℝ, M.map Complex.ofReal = f M := fun _ => rfl
    simp only [entrywiseLeftDeriv_tW hs, dRm_tW hs, e1, eW, tW, add_mul, mul_add, ← mul_kronecker_mul, a1, Matrix.one_mul, Matrix.mul_one,
      sub_kronecker₂, pow_zero, one_smul]
    abel
  rw [dK, Finset.sum_congr rfl fun i _ => t i, ← finset_sum_kronecker, Finset.sum_sub_distrib, ch', sub_self]
  simp
theorem chain_tW (h : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) : Chain w (tW w Φ) := ⟨ker_tW h, deg0_tW h, dK_zero_tW_eq_zero h⟩
theorem fk_tW (x) : fk w (tW w Φ) x = w.φ Φ x := by
  have e : exteriorParityMatrix ℝ * Lam ((SymmetricComplexGL N).s • (1 : Matrix (Sy.ιP N) (Sy.ιP N) ℝ)) = 1 := by
    rw [Lam_smul_one, exteriorParityMatrix, diagonal_mul_diagonal, show (SymmetricComplexGL N).s = -1 from rfl, ← diagonal_one]
    congr 1; funext P; rw [← mul_pow]; simp
  rw [fk, ChainKernelIdentities.signedInvolution_eq_one_kronecker, tW, ← mul_kronecker_mul, trace_kronecker, Sym.CoefficientSystem.φ, Sym.sc, e, Matrix.one_mul, Matrix.one_mul]
  simp [trace, Complex.ofReal_sum]
end TwistedTraceFormula.RingValuedConvolution
end
end
section
open Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.ExteriorMultiplicationMatrices UnitaryBaseChange.Sy
section lam
variable {ι : Type} [Fintype ι] [LinearOrder ι]
theorem contDiff_Lam_entry (P Q : Finset ι) : ContDiff ℝ (⊤ : ℕ∞) fun a : ι → ι → ℂ => Lam (of a) P Q := by
  by_cases h : Q.card = P.card
  · simp only [Lam_apply, dif_pos h, det_apply, submatrix_apply, of_apply, Units.smul_def, zsmul_eq_mul]
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => contDiff_apply_apply ℝ ℂ _ _)
  · simp only [Lam_apply, dif_neg h]; exact contDiff_const
theorem hasDerivAt_matrix_mul_apply {κ : Type} [Fintype κ] {M N : ℝ → Matrix κ κ ℂ} {M' N' : Matrix κ κ ℂ} {t : ℝ}
    (hM : ∀ P Q, HasDerivAt (fun s => M s P Q) (M' P Q) t) (hN : ∀ P Q, HasDerivAt (fun s => N s P Q) (N' P Q) t)
    (P Q : κ) : HasDerivAt (fun s => (M s * N s) P Q) ((M' * N t + M t * N') P Q) t := by
  simp only [mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun U _ => (hM P U).mul (hN U Q)
theorem hasDerivAt_Lam_curve₂ (α : ℝ → Matrix ι ι ℂ) (v x : ι → ι → ℂ) (t : ℝ) (hx : α t = x)
    (h : ∀ i j, HasDerivAt (fun s => α s i j) (v i j) t) (P Q : Finset ι) :
    HasDerivAt (fun s => Lam (α s) P Q) (fderiv ℝ (fun a : ι → ι → ℂ => Lam (of a) P Q) x v) t := by
  have hα : HasDerivAt (fun s => (α s : ι → ι → ℂ)) (v : ι → ι → ℂ) t :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j
  have hf := ((contDiff_Lam_entry P Q).differentiable (by simp)).differentiableAt (x := x)
  subst hx
  exact hf.hasFDerivAt.comp_hasDerivAt t hα
theorem hasDerivAt_one_add_smul_entry (b : Matrix ι ι ℂ) (i j : ι) :
    HasDerivAt (fun s : ℝ => (1 + (s : ℂ) • b) i j) (b i j) 0 := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const (b i j)).const_add ((1 : Matrix ι ι ℂ) i j)
theorem line_Lam (b : Matrix ι ι ℂ) (P Q : Finset ι) :
    HasDerivAt (fun s : ℝ => Lam (1 + (s : ℂ) • b) P Q) (dLam b P Q) 0 := by
  set c : ℝ → Matrix ι ι ℂ := fun s => 1 + (s : ℂ) • b
  have hc0 : c 0 = 1 := by simp [c]
  let x1 : ι → ι → ℂ := (1 : Matrix ι ι ℂ)
  let vb : ι → ι → ℂ := b
  let D : Matrix (Finset ι) (Finset ι) ℂ := of fun P Q => fderiv ℝ (fun a : ι → ι → ℂ => Lam (of a) P Q) x1 vb
  have hD : ∀ P Q, HasDerivAt (fun s => Lam (c s) P Q) (D P Q) 0 := fun P Q =>
    hasDerivAt_Lam_curve₂ c vb x1 0 hc0 (hasDerivAt_one_add_smul_entry b) P Q
  suffices D = dLam b by rw [← this]; exact hD P Q
  refine ext_der _ _ (fun j => ?_) (fun P => ?_)
  · rw [dLam_eps']
    have hL : ∀ P Q, HasDerivAt (fun s => (Lam (c s) * eps ℂ j) P Q) ((D * eps ℂ j + Lam (c 0) * (0 : Matrix (Finset ι) (Finset ι) ℂ)) P Q) 0 :=
      hasDerivAt_matrix_mul_apply (N' := 0) hD (fun _ _ => hasDerivAt_const _ _)
    have hM : ∀ P U, HasDerivAt (fun s => (∑ i, c s i j • eps ℂ i) P U) ((∑ i, b i j • eps ℂ i) P U) 0 := by
      intro P U
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_one_add_smul_entry b i j).mul_const _
    have hR := hasDerivAt_matrix_mul_apply hM hD
    have e : ∀ P Q, (D * eps ℂ j + Lam (c 0) * (0 : Matrix (Finset ι) (Finset ι) ℂ)) P Q =
        ((∑ i, b i j • eps ℂ i) * Lam (c 0) + (∑ i, c 0 i j • eps ℂ i) * D) P Q := fun P Q =>
      (hL P Q).unique (by simp_rw [Lam_eps'] at hR ⊢; convert hR P Q using 1)
    have e' : D * eps ℂ j = (∑ i, b i j • eps ℂ i) + eps ℂ j * D := by
      ext P Q; have := e P Q
      simp only [hc0, Lam_one', mul_zero, add_zero, mul_one] at this
      rw [this]; congr 2; simp [one_apply]
    rw [e']; abel
  · rw [dLam_col]
    have h0 : HasDerivAt (fun s => Lam (c s) P ∅) 0 0 := by simp_rw [Lam_col]; exact hasDerivAt_const _ _
    exact (hD P ∅).unique h0
theorem hasDerivAt_Lam_zero (a : ℝ → Matrix ι ι ℂ) (b : Matrix ι ι ℂ) (h0 : a 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => a t i j) (b i j) 0) (P Q : Finset ι) :
    HasDerivAt (fun t => Lam (a t) P Q) (dLam b P Q) 0 := by
  have h1 := hasDerivAt_Lam_curve₂ a b (1 : Matrix ι ι ℂ) 0 h0 h P Q
  have h2 := hasDerivAt_Lam_curve₂ (fun s : ℝ => 1 + (s : ℂ) • b) b (1 : Matrix ι ι ℂ) 0 (by simp) (hasDerivAt_one_add_smul_entry b) P Q
  exact (h2.unique (line_Lam b P Q)) ▸ h1
end lam
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.ExteriorMultiplicationMatrices UnitaryBaseChange.Sy
variable {N : ℕ}
theorem tr_im {A B : M N} (hA : Aᴴ = A) (hB : Bᴴ = B) : (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA, hB, trace_mul_comm]
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith
theorem trace_Yv_mul_eq_ip {A : M N} (hA : Aᴴ = A) (i : ιP N) : (HermitianBasisMatrix₂ i * A).trace = (ip (HermitianBasisMatrix₂ i) A : ℂ) := by
  apply Complex.ext
  · simp [ip_eq_re_trace_of_hermitian (hermitian_conjTranspose_Yv i)]
  · simp [tr_im (hermitian_conjTranspose_Yv i) hA]
theorem trace_Yv_mul_Yv (i j : ιP N) : (HermitianBasisMatrix₂ i * HermitianBasisMatrix₂ j).trace = if i = j then 1 else 0 := by
  rw [trace_Yv_mul_eq_ip (hermitian_conjTranspose_Yv j), ip_Yv_Yv_orthonormal]; split_ifs <;> simp
theorem comp_h {A : M N} (hA : Aᴴ = A) : ∑ i, (HermitianBasisMatrix₂ i * A).trace • HermitianBasisMatrix₂ i = A := by
  conv_rhs => rw [← sum_ip_smul_Yv_of_hermitian hA]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_Yv_mul_eq_ip hA]; ext a b; simp
theorem comp (Z : M N) : ∑ i, (HermitianBasisMatrix₂ i * Z).trace • HermitianBasisMatrix₂ i = Z := by
  obtain ⟨A, B, a, b, e⟩ : ∃ A B : M N, Aᴴ = A ∧ Bᴴ = B ∧ Z = A + Complex.I • B := by
    refine ⟨(1 / 2 : ℂ) • (Z + Zᴴ), (-Complex.I / 2) • (Z - Zᴴ), ?_, ?_, ?_⟩
    · simp only [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
      rw [add_comm]; congr 1; simp
    · simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      ext p q; simp; ring
    · ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf; simp; ring
  have l : ∀ i, (HermitianBasisMatrix₂ i * Z).trace • HermitianBasisMatrix₂ i = (HermitianBasisMatrix₂ i * A).trace • HermitianBasisMatrix₂ i + Complex.I • (HermitianBasisMatrix₂ i * B).trace • HermitianBasisMatrix₂ i := fun i => by
    conv_lhs => rw [e]
    rw [mul_add, trace_add, mul_smul_comm, trace_smul, add_smul, smul_smul, smul_eq_mul]
  simp only [l, Finset.sum_add_distrib, ← Finset.smul_sum, comp_h a, comp_h b]
  exact e.symm
def tau (x : GL (Fin N) ℂ) : Matrix (ιP N) (ιP N) ℂ := of fun i j => (HermitianBasisMatrix₂ i * (x.val * HermitianBasisMatrix₂ j * (x⁻¹).val)).trace
def aM (Z : M N) : Matrix (ιP N) (ιP N) ℂ := of fun i j => (HermitianBasisMatrix₂ i * (Z * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * Z)).trace
theorem tau_ap (x : GL (Fin N) ℂ) (i j) : tau x i j = (HermitianBasisMatrix₂ i * (x.val * HermitianBasisMatrix₂ j * (x⁻¹).val)).trace := rfl
theorem aM_ap (Z : M N) (i j) : aM Z i j = (HermitianBasisMatrix₂ i * (Z * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * Z)).trace := rfl
theorem conj_exp (x : GL (Fin N) ℂ) (j) : x.val * HermitianBasisMatrix₂ j * (x⁻¹).val = ∑ i, tau x i j • HermitianBasisMatrix₂ i := (comp _).symm
theorem commutator_Yv_eq_sum (Z : M N) (j) : Z * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * Z = ∑ i, aM Z i j • HermitianBasisMatrix₂ i := (comp _).symm
theorem tr_sum (i : ιP N) (c : ιP N → ℂ) (U V : M N) :
    (HermitianBasisMatrix₂ i * (U * (∑ k, c k • HermitianBasisMatrix₂ k) * V)).trace = ∑ k, c k * (HermitianBasisMatrix₂ i * (U * HermitianBasisMatrix₂ k * V)).trace := by
  simp only [Finset.mul_sum, Finset.sum_mul, trace_sum, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
theorem tau_mul (x y : GL (Fin N) ℂ) : tau (x * y) = tau x * tau y := by
  ext i j
  have e : tau (x * y) i j = (HermitianBasisMatrix₂ i * (x.val * (y.val * HermitianBasisMatrix₂ j * (y⁻¹).val) * (x⁻¹).val)).trace := by
    rw [tau_ap, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]; simp only [Matrix.mul_assoc]
  rw [e, conj_exp y j, tr_sum, mul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
theorem tau_one : tau (1 : GL (Fin N) ℂ) = 1 := by
  ext i j; simp [tau_ap, trace_Yv_mul_Yv, one_apply]
theorem tau_T (x : GL (Fin N) ℂ) : (tau x)ᵀ = tau x⁻¹ := by
  ext i j
  simp only [transpose_apply, tau_ap, inv_inv]
  calc (HermitianBasisMatrix₂ j * (x.val * HermitianBasisMatrix₂ i * (x⁻¹).val)).trace = ((HermitianBasisMatrix₂ j * x.val * HermitianBasisMatrix₂ i) * (x⁻¹).val).trace := by simp only [Matrix.mul_assoc]
    _ = ((x⁻¹).val * (HermitianBasisMatrix₂ j * x.val * HermitianBasisMatrix₂ i)).trace := trace_mul_comm _ _
    _ = (((x⁻¹).val * (HermitianBasisMatrix₂ j * x.val)) * HermitianBasisMatrix₂ i).trace := by simp only [Matrix.mul_assoc]
    _ = (HermitianBasisMatrix₂ i * ((x⁻¹).val * (HermitianBasisMatrix₂ j * x.val))).trace := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]
theorem tau_mul_transpose (x : GL (Fin N) ℂ) : tau x * (tau x)ᵀ = 1 := by rw [tau_T, ← tau_mul, mul_inv_cancel, tau_one]
theorem tau_To (x : GL (Fin N) ℂ) : (tau x)ᵀ * tau x = 1 := by rw [tau_T, ← tau_mul, inv_mul_cancel, tau_one]
theorem tau_K {k : GL (Fin N) ℂ} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) : tau k = (adp k).map Complex.ofReal := by
  ext i j
  have h : (k.val * HermitianBasisMatrix₂ j * (k⁻¹).val)ᴴ = k.val * HermitianBasisMatrix₂ j * (k⁻¹).val := by
    rw [inv_val_eq_conjTranspose_of_unitary hk]; exact conj_herm (hermitian_conjTranspose_Yv j)
  rw [tau_ap, trace_Yv_mul_eq_ip h]; rfl
theorem tau_a (x : GL (Fin N) ℂ) (Z : M N) : tau x * aM Z = aM (x.val * Z * (x⁻¹).val) * tau x := by
  ext i j
  have hx : (x⁻¹).val * x.val = 1 := by rw [← Units.val_mul]; simp
  have l : (tau x * aM Z) i j = (HermitianBasisMatrix₂ i * (x.val * (Z * HermitianBasisMatrix₂ j - HermitianBasisMatrix₂ j * Z) * (x⁻¹).val)).trace := by
    rw [commutator_Yv_eq_sum, tr_sum, mul_apply]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have r : (aM (x.val * Z * (x⁻¹).val) * tau x) i j = (HermitianBasisMatrix₂ i * (x.val * Z * (x⁻¹).val * (x.val * HermitianBasisMatrix₂ j * (x⁻¹).val) -
      (x.val * HermitianBasisMatrix₂ j * (x⁻¹).val) * (x.val * Z * (x⁻¹).val))).trace := by
    conv_rhs => rw [conj_exp x j]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, trace_sum, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, trace_smul, smul_eq_mul, mul_apply, aM_ap]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [l, r]; congr 2
  have s1 : x.val * Z * (x⁻¹).val * (x.val * HermitianBasisMatrix₂ j * (x⁻¹).val) = x.val * (Z * HermitianBasisMatrix₂ j) * (x⁻¹).val := by
    calc _ = x.val * Z * ((x⁻¹).val * x.val) * HermitianBasisMatrix₂ j * (x⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hx]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  have s2 : (x.val * HermitianBasisMatrix₂ j * (x⁻¹).val) * (x.val * Z * (x⁻¹).val) = x.val * (HermitianBasisMatrix₂ j * Z) * (x⁻¹).val := by
    calc _ = x.val * HermitianBasisMatrix₂ j * ((x⁻¹).val * x.val) * Z * (x⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hx]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [s1, s2, Matrix.mul_sub, Matrix.sub_mul]
theorem aM_sum (c : ιP N → ℂ) (Z : ιP N → M N) : aM (∑ q, c q • Z q) = ∑ q, c q • aM (Z q) := by
  ext i j
  simp only [aM_ap, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_sub_distrib, ← smul_sub, trace_sum, trace_smul, smul_eq_mul]
section hasIntegral_antiholomorphic_mul_gaussian_via_fock
variable {ι : Type} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
theorem Lam_iota (τ : Matrix ι ι ℂ) (h : τᵀ * τ = 1) (m : ι) :
    Lam τ * (eps ℂ m)ᵀ = (∑ j, τ j m • (eps ℂ j)ᵀ) * Lam τ := by
  have a : ∀ j, (eps ℂ j)ᵀ * Lam τ = Lam τ * ∑ i, τ j i • (eps ℂ i)ᵀ := fun j => by
    have := congrArg transpose (Lam_eps τᵀ j)
    simp only [transpose_mul, ← Lam_transpose, transpose_transpose, transpose_sum, transpose_smul, transpose_apply] at this
    exact this
  have b : (∑ j, τ j m • (eps ℂ j)ᵀ) * Lam τ = Lam τ * ∑ i, (τᵀ * τ) m i • (eps ℂ i)ᵀ := by
    simp only [Finset.sum_mul, smul_mul_assoc, a, mul_apply, transpose_apply, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    rw [Finset.sum_comm]
  rw [b, h]; simp [one_apply, ite_smul]
theorem dLam_sum {J : Type} (s : Finset J) (c : J → ℂ) (a : J → Matrix ι ι ℂ) :
    dLam (∑ q ∈ s, c q • a q) = ∑ q ∈ s, c q • dLam (a q) := by
  simp only [dLam, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  symm; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
theorem Lam_dLam (τ b : Matrix ι ι ℂ) (h : τᵀ * τ = 1) : Lam τ * dLam b = dLam (τ * b * τᵀ) * Lam τ := by
  have a : ∀ i j : ι, Lam τ * (eps ℂ i * (eps ℂ j)ᵀ) = (∑ p, ∑ q, (τ p i * τ q j) • (eps ℂ p * (eps ℂ q)ᵀ)) * Lam τ := fun i j => by
    rw [← Matrix.mul_assoc, Lam_eps, Matrix.mul_assoc, Lam_iota τ h, ← Matrix.mul_assoc]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]
  have e : ∀ p q, (τ * b * τᵀ) p q = ∑ i, ∑ j, b i j * (τ p i * τ q j) := fun p q => by
    simp only [mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have s4 : ∀ f : ι → ι → ι → ι → Matrix (Finset ι) (Finset ι) ℂ, ∑ i, ∑ j, ∑ p, ∑ q, f i j p q = ∑ p, ∑ q, ∑ i, ∑ j, f i j p q := fun f => by
    calc _ = ∑ i, ∑ p, ∑ j, ∑ q, f i j p q := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ p, ∑ q, ∑ j, f i j p q := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ q, ∑ j, f i j p q := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have d : dLam (τ * b * τᵀ) = ∑ i, ∑ j, ∑ p, ∑ q, (b i j * (τ p i * τ q j)) • (eps ℂ p * (eps ℂ q)ᵀ) := by
    rw [s4]; simp only [dLam, e, Finset.sum_smul]
  rw [d]
  simp only [dLam, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, a, Finset.smul_sum, smul_smul]
end hasIntegral_antiholomorphic_mul_gaussian_via_fock
def CubicExteriorElement : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ := ∑ i, eps ℂ i * dLam (aM (HermitianBasisMatrix₂ i))
theorem Bm' : ∑ i, dLam (aM (HermitianBasisMatrix₂ i)) * eps ℂ i = (CubicExteriorElement : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have := dLam_eps (aM (HermitianBasisMatrix₂ k)) k
  have z : ∑ i, aM (HermitianBasisMatrix₂ k) i k • eps ℂ i = 0 := Finset.sum_eq_zero fun i _ => by simp [aM_ap]
  rw [z, sub_eq_zero] at this
  exact this
theorem Lam_B (x : GL (Fin N) ℂ) : Lam (tau x) * CubicExteriorElement = CubicExteriorElement * Lam (tau x) := by
  have t : ∀ i, tau x * aM (HermitianBasisMatrix₂ i) * (tau x)ᵀ = ∑ q, tau x q i • aM (HermitianBasisMatrix₂ q) := fun i => by
    rw [tau_a, Matrix.mul_assoc, tau_mul_transpose, Matrix.mul_one, conj_exp, aM_sum]
  have a : ∀ i, Lam (tau x) * (eps ℂ i * dLam (aM (HermitianBasisMatrix₂ i))) =
      (∑ p, ∑ q, (tau x p i * tau x q i) • (eps ℂ p * dLam (aM (HermitianBasisMatrix₂ q)))) * Lam (tau x) := fun i => by
    rw [← Matrix.mul_assoc, Lam_eps, Matrix.mul_assoc, Lam_dLam _ _ (tau_To x), t, dLam_sum, ← Matrix.mul_assoc]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]
  have s : ∑ i, ∑ p, ∑ q, (tau x p i * tau x q i) • (eps ℂ p * dLam (aM (HermitianBasisMatrix₂ q))) =
      (CubicExteriorElement : Matrix (Finset (ιP N)) (Finset (ιP N)) ℂ) := by
    rw [Finset.sum_comm]
    simp only [CubicExteriorElement]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    have o : ∀ q, ∑ i, (tau x p i * tau x q i) = if p = q then 1 else 0 := fun q => by
      have := congrFun (congrFun (tau_mul_transpose x) p) q
      simpa [mul_apply, one_apply] using this
    simp only [← Finset.sum_smul, o, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [CubicExteriorElement, Finset.mul_sum, a]
  rw [← Finset.sum_mul]
  exact congrArg (· * Lam (tau x)) s

end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
def CochainIndexRep (x : GC N) : CochainMatrix N δ := Lam (tau x) ⊗ₖ w.W x
def dE (Z : (SymmetricComplexGL N).g) : CochainMatrix N δ := dLam (aM Z.1) ⊗ₖ (1 : Matrix δ δ ℂ) + (1 : Matrix _ _ ℂ) ⊗ₖ w.dW Z
theorem cochainIndexRep_mul (x y : GC N) : CochainIndexRep w (x * y) = CochainIndexRep w x * CochainIndexRep w y := by
  simp only [CochainIndexRep, tau_mul, Lam_mul, map_mul, mul_kronecker_mul]
theorem cochainIndexRep_one : CochainIndexRep w (1 : GC N) = 1 := by simp [CochainIndexRep, tau_one, Lam_one, map_one, kronecker_one]
theorem cochainIndexRep_eq_kA {g : GC N} (hg : g ∈ (SymmetricComplexGL N).K) : CochainIndexRep w g = kA w g := by
  have h := tau_K (N := N) (k := g) hg
  rw [CochainIndexRep, kA, h]; congr 1; exact (Lam_map Complex.ofRealHom ((SymmetricComplexGL N).adp g)).symm
theorem smooth_val₂ : IsLocallySmoothRestriction (LL N) fun x : GC N => x.val := smooth_r₂ (L := LL N)
theorem smooth_inv_val : IsLocallySmoothRestriction (LL N) fun x : GC N => (x⁻¹).val := (smooth_r₂ (L := LL N)).inv
theorem smooth_trace {f : GC N → M N} (h : IsLocallySmoothRestriction (LL N) f) : IsLocallySmoothRestriction (LL N) fun x => (f x).trace := by
  simp only [Matrix.trace, diag_apply]
  exact IsLocallySmoothRestriction.sum _ fun a => h.comp (enC a a).contDiff
theorem smooth_tau_entry (i j : ιP N) : IsLocallySmoothRestriction (LL N) fun x : GC N => tau x i j := by
  have a : IsLocallySmoothRestriction (LL N) fun x : GC N => x.val * HermitianBasisMatrix₂ j := smooth_val₂.mul (smooth_const_lieGroup (HermitianBasisMatrix₂ j))
  have b : IsLocallySmoothRestriction (LL N) fun x : GC N => x.val * HermitianBasisMatrix₂ j * (x⁻¹).val := a.mul smooth_inv_val
  have c : IsLocallySmoothRestriction (LL N) fun x : GC N => HermitianBasisMatrix₂ i * (x.val * HermitianBasisMatrix₂ j * (x⁻¹).val) := (smooth_const_lieGroup (HermitianBasisMatrix₂ i)).mul b
  exact smooth_trace c
theorem smooth_Lam_tau_apply (P Q : Finset (ιP N)) : IsLocallySmoothRestriction (LL N) fun x : GC N => Lam (tau x) P Q := by
  have t : IsLocallySmoothRestriction (LL N) fun x : GC N => (fun i j => tau x i j : ιP N → ιP N → ℂ) :=
    IsLocallySmoothRestriction.pi fun i => IsLocallySmoothRestriction.pi fun j => smooth_tau_entry i j
  exact t.comp (f := fun a : ιP N → ιP N → ℂ => Lam (of a) P Q) (contDiff_Lam_entry P Q)
theorem smooth_EE₂ : IsLocallySmoothRestriction (LL N) (CochainIndexRep w) := smM fun p q x => by
  have e2 : IsLocallySmoothRestriction (LL N) fun x => w.W x p.2 q.2 := fun x => w.sm p.2 q.2 x
  exact ((smooth_Lam_tau_apply p.1 q.1).mul e2) x
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
abbrev mkZ (Z : M N) : (SymmetricComplexGL N).g := ⟨Z, Submodule.mem_top⟩
theorem hasDerivAt_ex_val_zero (Z : (SymmetricComplexGL N).g) : HasDerivAt (fun t => ((SymmetricComplexGL N).ex Z t).val) Z.1 0 := by
  have := cL (L := LL N) Z 1
  simp at this
  exact this
theorem hasDerivAt_ex_inv_val_zero (Z : (SymmetricComplexGL N).g) : HasDerivAt (fun t => (((SymmetricComplexGL N).ex Z t)⁻¹).val) (-Z.1) 0 := by
  have a : HasDerivAt (fun t => ((SymmetricComplexGL N).ex Z t).val) Z.1 (-(0 : ℝ)) := by simpa using hasDerivAt_ex_val_zero Z
  have b := a.scomp (0 : ℝ) (hasDerivAt_neg 0)
  have e : ∀ t, (((SymmetricComplexGL N).ex Z t)⁻¹).val = ((SymmetricComplexGL N).ex Z (-t)).val := fun t => by rw [ex_neg' (L := LL N)]
  simp only [e]
  simp at b
  exact b
theorem hasDerivAt_trace {f : ℝ → M N} {v : M N} (h : HasDerivAt f v 0) : HasDerivAt (fun t => (f t).trace) v.trace 0 := by
  simp only [Matrix.trace, diag_apply]
  exact HasDerivAt.fun_sum fun a _ => hdE h a a
theorem hasDerivAt_tau_ex (Z : (SymmetricComplexGL N).g) (i j : ιP N) : HasDerivAt (fun t => tau ((SymmetricComplexGL N).ex Z t) i j) (aM Z.1 i j) 0 := by
  have a := ((hasDerivAt_ex_val_zero Z).mul_const (HermitianBasisMatrix₂ j)).mul (hasDerivAt_ex_inv_val_zero Z)
  have b := hasDerivAt_trace (a.const_mul (HermitianBasisMatrix₂ i))
  refine b.congr_deriv ?_
  have e0 : (SymmetricComplexGL N).ex Z 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero Z
  rw [e0]
  simp [aM_ap, sub_eq_add_neg, Matrix.mul_neg]
theorem hasDerivAt_EE_ex (Z : (SymmetricComplexGL N).g) (P Q : CochainIndex N δ) : HasDerivAt (fun t => CochainIndexRep w ((SymmetricComplexGL N).ex Z t) P Q) (dE w Z P Q) 0 := by
  have e0 : (SymmetricComplexGL N).ex Z 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero Z
  have h1 := hasDerivAt_Lam_zero (fun t => tau ((SymmetricComplexGL N).ex Z t)) (aM Z.1) (by simp only [e0]; exact tau_one) (hasDerivAt_tau_ex Z) P.1 Q.1
  have h2 := h1.fun_mul (w.hasDerivAtCoefficient Z P.2 Q.2)
  refine h2.congr_deriv ?_
  simp only [e0, tau_one, Lam_one, map_one, dE, Matrix.add_apply, kroneckerMap_apply]
structure BK (φ : GC N → ℂ) : Prop where
  sm : IsLocallySmoothRestriction (LL N) φ
  cs : HasCompactSupport φ
  kl : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, φ (g * x) = φ x
  kr : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, φ (x * g) = φ x
def pE (φ : GC N → ℂ) (x : GC N) : CochainMatrix N δ := φ x • CochainIndexRep w x
variable {w} {φ : GC N → ℂ}
theorem ker_pE (h : BK φ) : Ker w (pE w φ) := by
  refine ⟨fun p q x => ?_, HasCompactSupport.intro h.cs.isCompact fun x hx => ?_, fun g hg x => ?_, fun g hg x => ?_⟩
  · exact (h.sm.mul ((smooth_EE₂ w).comp (enC p q).contDiff)) x
  · simp [pE, image_eq_zero_of_notMem_tsupport hx]
  · simp only [pE, h.kl g hg, cochainIndexRep_mul, cochainIndexRep_eq_kA w hg, mul_smul_comm]
  · simp only [pE, h.kr g hg, cochainIndexRep_mul, cochainIndexRep_eq_kA w hg, smul_mul_assoc]
theorem deg0_pE : Deg0 (pE w φ) := fun x P Q hPQ => by
  by_contra c
  exact hPQ (by simp [pE, CochainIndexRep, kroneckerMap_apply, Lam_deg (tau x) P.1 Q.1 (Ne.symm c)])
theorem entrywiseLeftDeriv_pE (h : IsLocallySmoothRestriction (LL N) φ) (Z x) : entrywiseLeftDeriv Z (pE w φ) x = dL (LL N) Z φ x • CochainIndexRep w x + φ x • (dE w Z * CochainIndexRep w x) := by
  ext P Q
  have e0 : (SymmetricComplexGL N).ex Z 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero Z
  have d2 : HasDerivAt (fun t => (CochainIndexRep w ((SymmetricComplexGL N).ex Z t) * CochainIndexRep w x) P Q) ((dE w Z * CochainIndexRep w x) P Q) 0 := by
    simp only [mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_EE_ex w Z P c).mul_const _
  have := ((h.hL Z x).mul d2).deriv
  simp only [e0, one_mul] at this
  simp only [entrywiseLeftDeriv, of_apply, pE, Matrix.smul_apply, cochainIndexRep_mul, smul_eq_mul, Matrix.add_apply, cochainIndexRep_one]
  simp only [cochainIndexRep_one, one_mul] at this
  exact this
theorem rightDeriv_smul_cochainIndexRep (h : IsLocallySmoothRestriction (LL N) φ) (Z x) : dRm Z (pE w φ) x = rightLieDerivative₂ (LL N) Z φ x • CochainIndexRep w x + φ x • (CochainIndexRep w x * dE w Z) := by
  ext P Q
  have e0 : (SymmetricComplexGL N).ex Z 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero Z
  have d2 : HasDerivAt (fun t => (CochainIndexRep w x * CochainIndexRep w ((SymmetricComplexGL N).ex Z t)) P Q) ((CochainIndexRep w x * dE w Z) P Q) 0 := by
    simp only [mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_EE_ex w Z c Q).const_mul _
  have := ((h.hR Z x).mul d2).deriv
  simp only [e0, mul_one] at this
  simp only [dRm, of_apply, pE, Matrix.smul_apply, cochainIndexRep_mul, smul_eq_mul, Matrix.add_apply, cochainIndexRep_one]
  simp only [cochainIndexRep_one, mul_one] at this
  exact this
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {φ : GC N → ℂ}
theorem conjTranspose_I_smul_Yv (j : ιP N) : (Complex.I • HermitianBasisMatrix₂ j)ᴴ = -(Complex.I • HermitianBasisMatrix₂ j) := by
  rw [conjTranspose_smul, hermitian_conjTranspose_Yv]; simp
theorem ex_I_smul_Yv_mem_K (j : ιP N) (t : ℝ) : (SymmetricComplexGL N).ex (mkZ (Complex.I • HermitianBasisMatrix₂ j)) t ∈ (SymmetricComplexGL N).K := exp_skewHermitian_mem_unitary (conjTranspose_I_smul_Yv j) t
theorem dL_I_smul_Yv_eq_zero (h : BK φ) (j x) : dL (LL N) (mkZ (Complex.I • HermitianBasisMatrix₂ j)) φ x = 0 := by
  simp only [dL]
  have : (fun t => φ ((LL N).ex (mkZ (Complex.I • HermitianBasisMatrix₂ j)) t * x)) = fun _ => φ x := funext fun t => h.kl _ (ex_I_smul_Yv_mem_K j t) x
  rw [this]; simp
theorem dR_I_smul_Yv_eq_zero (h : BK φ) (j x) : rightLieDerivative₂ (LL N) (mkZ (Complex.I • HermitianBasisMatrix₂ j)) φ x = 0 := by
  simp only [rightLieDerivative₂]
  have : (fun t => φ (x * (LL N).ex (mkZ (Complex.I • HermitianBasisMatrix₂ j)) t)) = fun _ => φ x := funext fun t => h.kr _ (ex_I_smul_Yv_mem_K j t) x
  rw [this]; simp
theorem r_eq (h : BK φ) (x : GC N) (i : ιP N) : rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) φ x = ∑ j, tau x j i * dL (LL N) ((SymmetricComplexGL N).Y j) φ x := by
  obtain ⟨T, -, hl, hr⟩ := h.sm.exT x
  have sk : ∀ j, T (Complex.I • (HermitianBasisMatrix₂ j * x.val)) = 0 := fun j => by
    have := hl (mkZ (Complex.I • HermitianBasisMatrix₂ j)); rw [dL_I_smul_Yv_eq_zero h] at this
    rw [← smul_mul_assoc]; exact this.symm
  have lj : ∀ j, T (HermitianBasisMatrix₂ j * x.val) = dL (LL N) ((SymmetricComplexGL N).Y j) φ x := fun j => (hl ((SymmetricComplexGL N).Y j)).symm
  have cs : ∀ (c : ℂ) j, T (c • (HermitianBasisMatrix₂ j * x.val)) = (c.re : ℂ) * dL (LL N) ((SymmetricComplexGL N).Y j) φ x := fun c j => by
    have e : c • (HermitianBasisMatrix₂ j * x.val) = c.re • (HermitianBasisMatrix₂ j * x.val) + c.im • (Complex.I • (HermitianBasisMatrix₂ j * x.val)) := by
      ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
      conv_lhs => rw [← Complex.re_add_im c]
      ring
    rw [e, map_add, map_smul, map_smul, sk, lj]; simp
  have key : ∀ i, x.val * HermitianBasisMatrix₂ i = ∑ j, tau x j i • (HermitianBasisMatrix₂ j * x.val) := fun i => by
    have hx : (x⁻¹).val * x.val = 1 := by rw [← Units.val_mul]; simp
    have := congrArg (· * x.val) (conj_exp x i)
    simp only [Matrix.mul_assoc, hx, Matrix.mul_one, Finset.sum_mul, smul_mul_assoc] at this
    exact this
  have r1 : rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) φ x = ∑ j, ((tau x j i).re : ℂ) * dL (LL N) ((SymmetricComplexGL N).Y j) φ x := by
    rw [hr]; show T (x.val * HermitianBasisMatrix₂ i) = _
    rw [key, map_sum]; exact Finset.sum_congr rfl fun j _ => cs _ j
  have r2 : ∑ j, ((tau x j i).im : ℂ) * dL (LL N) ((SymmetricComplexGL N).Y j) φ x = 0 := by
    have a := hr (mkZ (Complex.I • HermitianBasisMatrix₂ i))
    rw [dR_I_smul_Yv_eq_zero h] at a
    have b : x.val * (Complex.I • HermitianBasisMatrix₂ i) = ∑ j, (Complex.I * tau x j i) • (HermitianBasisMatrix₂ j * x.val) := by
      rw [mul_smul_comm, key, Finset.smul_sum]; simp only [smul_smul]
    have a' : T (∑ j, (Complex.I * tau x j i) • (HermitianBasisMatrix₂ j * x.val)) = 0 := by rw [← b]; exact a.symm
    rw [map_sum] at a'
    simp only [cs, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.ofReal_neg, neg_mul,
      Finset.sum_neg_distrib, neg_eq_zero] at a'
    exact a'
  have e : ∀ j, tau x j i * dL (LL N) ((SymmetricComplexGL N).Y j) φ x = ((tau x j i).re : ℂ) * dL (LL N) ((SymmetricComplexGL N).Y j) φ x +
      Complex.I * (((tau x j i).im : ℂ) * dL (LL N) ((SymmetricComplexGL N).Y j) φ x) := fun j => by
    conv_lhs => rw [← Complex.re_add_im (tau x j i)]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, r2, mul_zero, add_zero, r1]
theorem rl (h : BK φ) (x : GC N) (k : ιP N) :
    ∑ i, tau x k i * rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) φ x = dL (LL N) ((SymmetricComplexGL N).Y k) φ x := by
  simp only [r_eq h, Finset.mul_sum]
  rw [Finset.sum_comm]
  have o : ∀ j, ∑ i, tau x k i * tau x j i = if k = j then 1 else 0 := fun j => by
    simpa [mul_apply, one_apply] using congrFun (congrFun (tau_mul_transpose x) k) j
  simp only [← mul_assoc, ← Finset.sum_mul, o, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
theorem wedge_repDeriv_relation (i : ιP N) (Z : (SymmetricComplexGL N).g) : e1 (δ := δ) i * dE w Z = (eps ℂ i * dLam (aM Z.1)) ⊗ₖ (1 : Matrix δ δ ℂ) + eps ℂ i ⊗ₖ w.dW Z := by
  simp only [e1, dE, mul_add, ← mul_kronecker_mul, one_mul, mul_one]
theorem dE_mul_e1 (i : ιP N) (Z : (SymmetricComplexGL N).g) : dE w Z * e1 (δ := δ) i = (dLam (aM Z.1) * eps ℂ i) ⊗ₖ (1 : Matrix δ δ ℂ) + eps ℂ i ⊗ₖ w.dW Z := by
  simp only [e1, dE, add_mul, ← mul_kronecker_mul, one_mul, mul_one]
theorem E_e (x : GC N) (i : ιP N) : CochainIndexRep w x * e1 i = ∑ j, tau x j i • (e1 j * CochainIndexRep w x) := by
  simp only [CochainIndexRep, e1, ← mul_kronecker_mul, one_mul, mul_one, Lam_eps, Finset.sum_mul]
  rw [finset_sum_kronecker]; simp only [smul_mul_assoc, smul_kronecker]
theorem B_E (x : GC N) : (CubicExteriorElement ⊗ₖ (1 : Matrix δ δ ℂ)) * CochainIndexRep w x = CochainIndexRep w x * (CubicExteriorElement ⊗ₖ (1 : Matrix δ δ ℂ)) := by
  simp only [CochainIndexRep, ← mul_kronecker_mul, one_mul, mul_one, Lam_B]
theorem dK_zero_pE_eq_zero (h : BK φ) (x : GC N) : dK w 0 (pE w φ) x = 0 := by
  have t : ∀ i, ((-(e1 i * entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) (pE w φ) x) + eW w i * pE w φ x) -
      (-1 : ℂ) ^ 0 • (-(dRm ((SymmetricComplexGL N).Y i) (pE w φ) x * e1 i) + pE w φ x * eW w i)) =
      -(dL (LL N) ((SymmetricComplexGL N).Y i) φ x • (e1 i * CochainIndexRep w x)) + rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) φ x • (CochainIndexRep w x * e1 i)
      - φ x • (((eps ℂ i * dLam (aM (HermitianBasisMatrix₂ i))) ⊗ₖ (1 : Matrix δ δ ℂ)) * CochainIndexRep w x)
      + φ x • (CochainIndexRep w x * ((dLam (aM (HermitianBasisMatrix₂ i)) * eps ℂ i) ⊗ₖ (1 : Matrix δ δ ℂ))) := fun i => by
    have a : e1 i * (dE w ((SymmetricComplexGL N).Y i) * CochainIndexRep w x) = ((eps ℂ i * dLam (aM (HermitianBasisMatrix₂ i))) ⊗ₖ (1 : Matrix δ δ ℂ)) * CochainIndexRep w x + eW w i * CochainIndexRep w x := by
      rw [← Matrix.mul_assoc, wedge_repDeriv_relation, add_mul]; rfl
    have b : (CochainIndexRep w x * dE w ((SymmetricComplexGL N).Y i)) * e1 i = CochainIndexRep w x * ((dLam (aM (HermitianBasisMatrix₂ i)) * eps ℂ i) ⊗ₖ (1 : Matrix δ δ ℂ)) + CochainIndexRep w x * eW w i := by
      rw [Matrix.mul_assoc, dE_mul_e1, mul_add]; rfl
    rw [entrywiseLeftDeriv_pE h.sm, rightDeriv_smul_cochainIndexRep h.sm]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, a, b, pE, pow_zero, one_smul]
    module
  simp only [dK, t, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum]
  have c1 : ∑ i, ((eps ℂ i * dLam (aM (HermitianBasisMatrix₂ i))) ⊗ₖ (1 : Matrix δ δ ℂ)) * CochainIndexRep w x = (CubicExteriorElement ⊗ₖ (1 : Matrix δ δ ℂ)) * CochainIndexRep w x := by
    rw [← Finset.sum_mul, ← finset_sum_kronecker]; rfl
  have c2 : ∑ i, CochainIndexRep w x * ((dLam (aM (HermitianBasisMatrix₂ i)) * eps ℂ i) ⊗ₖ (1 : Matrix δ δ ℂ)) = CochainIndexRep w x * (CubicExteriorElement ⊗ₖ (1 : Matrix δ δ ℂ)) := by
    rw [← Finset.mul_sum, ← finset_sum_kronecker, Bm']
  have c3 : ∑ i, rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) φ x • (CochainIndexRep w x * e1 i) = ∑ k, dL (LL N) ((SymmetricComplexGL N).Y k) φ x • (e1 k * CochainIndexRep w x) := by
    simp only [E_e, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul, ← rl h x k]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [c1, c2, c3, B_E]; simp
theorem chain_pE (h : BK φ) : Chain w (pE w φ) := ⟨ker_pE h, deg0_pE, dK_zero_pE_eq_zero h⟩
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
section hasIntegral_antiholomorphic_mul_gaussian_via_fock
theorem aM_T (Z : M N) : (aM Z)ᵀ = -aM Z := by
  ext i j
  simp only [transpose_apply, aM_ap, Matrix.neg_apply, Matrix.mul_sub, trace_sub]
  have a : (HermitianBasisMatrix₂ j * (Z * HermitianBasisMatrix₂ i)).trace = (HermitianBasisMatrix₂ i * (HermitianBasisMatrix₂ j * Z)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
  have b : (HermitianBasisMatrix₂ j * (HermitianBasisMatrix₂ i * Z)).trace = (HermitianBasisMatrix₂ i * (Z * HermitianBasisMatrix₂ j)).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc]
  rw [a, b]; ring
theorem aM_cyc (i j l : ιP N) : aM (HermitianBasisMatrix₂ i) j l = -aM (HermitianBasisMatrix₂ j) i l := by
  simp only [aM_ap, Matrix.mul_sub, trace_sub]
  have a : (HermitianBasisMatrix₂ j * (HermitianBasisMatrix₂ i * HermitianBasisMatrix₂ l)).trace = (HermitianBasisMatrix₂ i * (HermitianBasisMatrix₂ l * HermitianBasisMatrix₂ j)).trace := by
    rw [trace_mul_comm, Matrix.mul_assoc]
  have b : (HermitianBasisMatrix₂ j * (HermitianBasisMatrix₂ l * HermitianBasisMatrix₂ i)).trace = (HermitianBasisMatrix₂ i * (HermitianBasisMatrix₂ j * HermitianBasisMatrix₂ l)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
  rw [a, b]; ring
theorem dLam_commutator_eps_transpose {ι : Type} [Fintype ι] [LinearOrder ι] [DecidableEq ι] (b : Matrix ι ι ℂ) (j : ι) :
    dLam b * (eps ℂ j)ᵀ - (eps ℂ j)ᵀ * dLam b = -∑ i, b j i • (eps ℂ i)ᵀ := by
  have := congrArg transpose (dLam_eps bᵀ j)
  simp only [transpose_sub, transpose_mul, ← dLam_transpose, transpose_transpose, transpose_sum, transpose_smul, transpose_apply] at this
  rw [← this]; abel
theorem sum_eps_mul_commutator_eq_dLam (j : ιP N) : ∑ i, eps ℂ i * (dLam (aM (HermitianBasisMatrix₂ i)) * (eps ℂ j)ᵀ - (eps ℂ j)ᵀ * dLam (aM (HermitianBasisMatrix₂ i))) = dLam (aM (HermitianBasisMatrix₂ j)) := by
  conv_rhs => rw [dLam]
  simp only [dLam_commutator_eps_transpose, mul_neg, Finset.mul_sum, mul_smul_comm, aM_cyc _ j, neg_smul, Finset.sum_neg_distrib, neg_neg]
theorem cubicExteriorElement_anticommutator_eps (j : ιP N) : CubicExteriorElement * (eps ℂ j)ᵀ + (eps ℂ j)ᵀ * CubicExteriorElement = (2 : ℂ) • dLam (aM (HermitianBasisMatrix₂ j)) := by
  have e : ∀ i, (eps ℂ j)ᵀ * (eps ℂ i * dLam (aM (HermitianBasisMatrix₂ i))) = (if i = j then dLam (aM (HermitianBasisMatrix₂ i)) else 0) -
      eps ℂ i * ((eps ℂ j)ᵀ * dLam (aM (HermitianBasisMatrix₂ i))) := fun i => by
    have := eps_iota (R := ℂ) i j
    rw [← Matrix.mul_assoc, eq_sub_iff_add_eq, ← Matrix.mul_assoc, ← add_mul, add_comm, this]
    split_ifs <;> simp
  simp only [CubicExteriorElement, Finset.sum_mul, Finset.mul_sum, e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have s := sum_eps_mul_commutator_eq_dLam j
  simp only [mul_sub, Finset.sum_sub_distrib] at s
  simp only [Matrix.mul_assoc]
  generalize (∑ x, eps ℂ x * (dLam (aM (HermitianBasisMatrix₂ x)) * (eps ℂ j)ᵀ)) = X at s ⊢
  generalize (∑ x, eps ℂ x * ((eps ℂ j)ᵀ * dLam (aM (HermitianBasisMatrix₂ x)))) = Y at s ⊢
  rw [← s]; module
end hasIntegral_antiholomorphic_mul_gaussian_via_fock
def io (j : ιP N) : CochainMatrix N δ := (eps ℂ j)ᵀ ⊗ₖ (1 : Matrix δ δ ℂ)
def BB : CochainMatrix N δ := CubicExteriorElement ⊗ₖ (1 : Matrix δ δ ℂ)
def TotalLeftLieDeriv (Z : M N) (B : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := dE w (mkZ Z) * B x - dL (LL N) (mkZ Z) B x
def ComplexLinearLeftLieDeriv (Z : M N) (B : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := TotalLeftLieDeriv w Z B x - Complex.I • TotalLeftLieDeriv w (Complex.I • Z) B x
def HolomorphicKernelDifferential (B : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := ∑ i, e1 i * ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ i) B x - BB * B x
def dEc (Z : M N) : CochainMatrix N δ := dE w (mkZ Z) - Complex.I • dE w (mkZ (Complex.I • Z))
theorem aM_I (Z : M N) : aM (Complex.I • Z) = Complex.I • aM Z := by
  ext i j; simp [aM_ap, Matrix.mul_sub, trace_sub]; ring
theorem dLam_I {ι : Type} [Fintype ι] [LinearOrder ι] [DecidableEq ι] (b : Matrix ι ι ℂ) : dLam (Complex.I • b) = Complex.I • dLam b := by
  simpa using dLam_sum ({()} : Finset Unit) (fun _ => Complex.I) (fun _ => b)
theorem kronecker_sub₂ {X Y Z U : Type} (B : Matrix Z U ℂ) (a b : Matrix X Y ℂ) : B ⊗ₖ (a - b) = B ⊗ₖ a - B ⊗ₖ b := by
  ext p q; simp [kroneckerMap_apply, mul_sub]
theorem dEc_eq (Z : M N) : dEc w Z = (2 : ℂ) • (dLam (aM Z) ⊗ₖ (1 : Matrix δ δ ℂ)) +
    (1 : Matrix _ _ ℂ) ⊗ₖ (w.dW (mkZ Z) - Complex.I • w.dW (mkZ (Complex.I • Z))) := by
  simp only [dEc, dE, aM_I, dLam_I, smul_kronecker, kronecker_smul, smul_add, smul_smul, Complex.I_mul_I, kronecker_sub₂]
  module
theorem dEc_commutator_io (Z : M N) (j : ιP N) : dEc w Z * io j - io j * dEc w Z =
    (2 : ℂ) • ((dLam (aM Z) * (eps ℂ j)ᵀ - (eps ℂ j)ᵀ * dLam (aM Z)) ⊗ₖ (1 : Matrix δ δ ℂ)) := by
  simp only [dEc_eq, io, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← mul_kronecker_mul, one_mul, mul_one, sub_kronecker₂]
  module
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {B : GC N → CochainMatrix N δ}
theorem dE_eq_dR_EE_one (Z : (SymmetricComplexGL N).g) : dE w Z = rightLieDerivative₂ (LL N) Z (CochainIndexRep w) 1 := by
  ext P Q
  have := hdE ((smooth_EE₂ w).hR Z 1) P Q
  simp only [one_mul] at this
  exact (hasDerivAt_EE_ex w Z P Q).unique this
theorem exists_linearMap_eq_Ll (hB : IsLocallySmoothRestriction (LL N) B) (x : GC N) : ∃ Ψ : M N →ₗ[ℝ] CochainMatrix N δ, ∀ Z, TotalLeftLieDeriv w Z B x = Ψ Z := by
  obtain ⟨T₀, -, -, h0⟩ := (smooth_EE₂ w).exT 1
  obtain ⟨T₁, -, h1, -⟩ := hB.exT x
  refine ⟨{ toFun := fun Z => T₀ Z * B x - T₁ (Z * x.val), map_add' := fun a b => ?_, map_smul' := fun c a => ?_ }, fun Z => ?_⟩
  · simp only [map_add, add_mul, Matrix.add_mul]; abel
  · simp only [map_smul, smul_mul_assoc, RingHom.id_apply, Matrix.smul_mul, smul_sub]
  · have a : dE w (mkZ Z) = T₀ Z := by rw [dE_eq_dR_EE_one, h0]; simp
    simp only [TotalLeftLieDeriv, a, h1]; rfl
theorem Lc_smul (hB : IsLocallySmoothRestriction (LL N) B) (x : GC N) (c : ℂ) (Z : M N) : ComplexLinearLeftLieDeriv w (c • Z) B x = c • ComplexLinearLeftLieDeriv w Z B x := by
  obtain ⟨Ψ, h⟩ := exists_linearMap_eq_Ll w hB x
  have e : ∀ (c : ℂ) (Z : M N), c • Z = c.re • Z + c.im • (Complex.I • Z) := fun c Z => by
    ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  have e2 : Complex.I • c • Z = (-c.im) • Z + c.re • (Complex.I • Z) := by
    rw [smul_smul, e (Complex.I * c)]; simp
  simp only [ComplexLinearLeftLieDeriv, h]
  rw [e2, e c Z]
  simp only [map_add, map_smul]
  ext p q
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  generalize Ψ Z p q = a
  generalize Ψ (Complex.I • Z) p q = b
  conv_rhs => rw [← Complex.re_add_im c]
  simp only [Complex.ofReal_neg]
  ring_nf
  simp only [Complex.I_sq]
  ring
theorem Lc_add (hB : IsLocallySmoothRestriction (LL N) B) (x : GC N) (Z Z' : M N) : ComplexLinearLeftLieDeriv w (Z + Z') B x = ComplexLinearLeftLieDeriv w Z B x + ComplexLinearLeftLieDeriv w Z' B x := by
  obtain ⟨Ψ, h⟩ := exists_linearMap_eq_Ll w hB x
  simp only [ComplexLinearLeftLieDeriv, h, smul_add, map_add, smul_sub]; abel
theorem Lc_zero (hB : IsLocallySmoothRestriction (LL N) B) (x : GC N) : ComplexLinearLeftLieDeriv w 0 B x = 0 := by
  obtain ⟨Ψ, h⟩ := exists_linearMap_eq_Ll w hB x
  simp [ComplexLinearLeftLieDeriv, h]
theorem Lc_sum (hB : IsLocallySmoothRestriction (LL N) B) (x : GC N) (c : ιP N → ℂ) (Z : ιP N → M N) :
    ComplexLinearLeftLieDeriv w (∑ q, c q • Z q) B x = ∑ q, c q • ComplexLinearLeftLieDeriv w (Z q) B x := by
  have : ∀ s : Finset (ιP N), ComplexLinearLeftLieDeriv w (∑ q ∈ s, c q • Z q) B x = ∑ q ∈ s, c q • ComplexLinearLeftLieDeriv w (Z q) B x := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [Lc_zero w hB x]
    | insert a s ha ih => simp only [Finset.sum_insert ha, Lc_add w hB, Lc_smul w hB, ih]
  exact this _
theorem Ll_eq_zero_of_skewHermitian (hB : IsLocallySmoothRestriction (LL N) B) (hl : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, B (g * x) = kA w g * B x) {X : M N} (hX : Xᴴ = -X) (x : GC N) :
    TotalLeftLieDeriv w X B x = 0 := by
  rw [TotalLeftLieDeriv, sub_eq_zero]
  ext P Q
  have a := hdE (hB.hL (mkZ X) x) P Q
  have b : HasDerivAt (fun t => (CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ X) t) * B x) P Q) ((dE w (mkZ X) * B x) P Q) 0 := by
    simp only [mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_EE_ex w _ P c).mul_const _
  have e : ∀ t, (CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ X) t) * B x) = B ((SymmetricComplexGL N).ex (mkZ X) t * x) := fun t => by
    have hk : (SymmetricComplexGL N).ex (mkZ X) t ∈ (SymmetricComplexGL N).K := exp_skewHermitian_mem_unitary hX t
    rw [hl _ hk, cochainIndexRep_eq_kA w hk]
  simp only [e] at b
  exact b.unique a
theorem Lt_eq (hB : IsLocallySmoothRestriction (LL N) B) (hl : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, B (g * x) = kA w g * B x) (x : GC N) : HolomorphicKernelDifferential w B x = DLk w B x := by
  have a : ∀ i, e1 i * ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ i) B x = ((eps ℂ i * dLam (aM (HermitianBasisMatrix₂ i))) ⊗ₖ (1 : Matrix δ δ ℂ)) * B x + eW w i * B x +
      (-e1 i : CochainMatrix N δ) * dL (LL N) ((SymmetricComplexGL N).Y i) B x := fun i => by
    rw [ComplexLinearLeftLieDeriv, Ll_eq_zero_of_skewHermitian w hB hl (conjTranspose_I_smul_Yv i), smul_zero, sub_zero, TotalLeftLieDeriv, mul_sub, ← Matrix.mul_assoc, wedge_repDeriv_relation, add_mul, neg_mul, sub_eq_add_neg]
    rfl
  have b : ∑ i, ((eps ℂ i * dLam (aM (HermitianBasisMatrix₂ i))) ⊗ₖ (1 : Matrix δ δ ℂ)) * B x = BB * B x := by
    rw [← Finset.sum_mul, ← finset_sum_kronecker]; rfl
  simp only [HolomorphicKernelDifferential, a, DLk, Finset.sum_add_distrib, b]
  abel
theorem complexLinearLeftLieDeriv_io_mul (hB : IsLocallySmoothRestriction (LL N) B) (j : ιP N) (Z : M N) (x : GC N) :
    ComplexLinearLeftLieDeriv w Z (fun y => io j * B y) x = io j * ComplexLinearLeftLieDeriv w Z B x + (dEc w Z * io j - io j * dEc w Z) * B x := by
  simp only [ComplexLinearLeftLieDeriv, TotalLeftLieDeriv, dL_const_mul hB, dEc, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc, smul_sub]
  abel
theorem contraction_wedge_relation (i j : ιP N) : e1 (δ := δ) i * io j + io j * e1 i = if i = j then 1 else 0 := by
  simp only [e1, io, ← mul_kronecker_mul, one_mul, ← add_kronecker, eps_iota]
  split_ifs <;> simp
theorem cartan_formula_Lt_io (hB : IsLocallySmoothRestriction (LL N) B) (j : ιP N) (x : GC N) :
    HolomorphicKernelDifferential w (fun y => io j * B y) x + io j * HolomorphicKernelDifferential w B x = ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ j) B x := by
  have a : ∑ i, e1 (δ := δ) i * (dEc w (HermitianBasisMatrix₂ i) * io j - io j * dEc w (HermitianBasisMatrix₂ i)) = (2 : ℂ) • (dLam (aM (HermitianBasisMatrix₂ j)) ⊗ₖ (1 : Matrix δ δ ℂ)) := by
    simp only [dEc_commutator_io, mul_smul_comm, e1, ← mul_kronecker_mul, one_mul]
    rw [← Finset.smul_sum, ← finset_sum_kronecker, sum_eps_mul_commutator_eq_dLam]
  have b : BB * io j + io j * BB = (2 : ℂ) • (dLam (aM (HermitianBasisMatrix₂ j)) ⊗ₖ (1 : Matrix δ δ ℂ)) := by
    simp only [BB, io, ← mul_kronecker_mul, one_mul, ← add_kronecker, cubicExteriorElement_anticommutator_eps, smul_kronecker]
  have c : ∑ i, (e1 (δ := δ) i * (io j * ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ i) B x) + io j * (e1 i * ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ i) B x)) = ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ j) B x := by
    simp only [← Matrix.mul_assoc, ← add_mul, contraction_wedge_relation, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have d : ∑ i, e1 (δ := δ) i * ((dEc w (HermitianBasisMatrix₂ i) * io j - io j * dEc w (HermitianBasisMatrix₂ i)) * B x) = (BB * io j + io j * BB) * B x := by
    rw [b, ← a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (Matrix.mul_assoc _ _ _).symm
  simp only [HolomorphicKernelDifferential, complexLinearLeftLieDeriv_io_mul w hB, mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
  rw [← c, Finset.sum_add_distrib, d, add_mul]
  simp only [Matrix.mul_assoc]
  abel
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {B : GC N → CochainMatrix N δ}
def KernelTranslate₂ (g : GC N) (B : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := CochainIndexRep w g * B (g⁻¹ * x)
def cj (g : GC N) (Z : M N) : M N := (g⁻¹).val * Z * g.val
theorem ex_mul_eq_mul_ex_cj (g : GC N) (Z : M N) (t : ℝ) : (SymmetricComplexGL N).ex (mkZ Z) t * g = g * (SymmetricComplexGL N).ex (mkZ (cj g Z)) t := by
  apply (LL N).emb.injective
  have e : ∀ (Z : (SymmetricComplexGL N).g), (LL N).r ((SymmetricComplexGL N).ex Z t) = NormedSpace.exp (t • Z.1) := fun Z => (LL N).r_ex Z t
  rw [map_mul, map_mul, e, e]
  show NormedSpace.exp (t • Z) * g.val = g.val * NormedSpace.exp (t • ((g⁻¹).val * Z * g.val))
  have := NormedSpace.exp_units_conj (y := g⁻¹) (x := t • Z)
  have c : t • ((g⁻¹).val * Z * g.val) = (g⁻¹).val * (t • Z) * (g⁻¹⁻¹).val := by simp
  rw [c]
  refine Eq.trans ?_ (congrArg (fun M => g.val * M) this).symm
  simp only [inv_inv]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  have : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  rw [this, Matrix.one_mul]
  rfl
theorem dE_mul_cochainIndexRep (g : GC N) (Z : M N) : dE w (mkZ Z) * CochainIndexRep w g = CochainIndexRep w g * dE w (mkZ (cj g Z)) := by
  ext P Q
  have a : HasDerivAt (fun t => (CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ Z) t) * CochainIndexRep w g) P Q) ((dE w (mkZ Z) * CochainIndexRep w g) P Q) 0 := by
    simp only [mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_EE_ex w _ P c).mul_const _
  have b : HasDerivAt (fun t => (CochainIndexRep w g * CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ (cj g Z)) t)) P Q) ((CochainIndexRep w g * dE w (mkZ (cj g Z))) P Q) 0 := by
    simp only [mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_EE_ex w _ c Q).const_mul _
  simp only [← cochainIndexRep_mul, ← ex_mul_eq_mul_ex_cj] at b
  simp only [← cochainIndexRep_mul] at a
  exact a.unique b
theorem smooth_Tg (hB : IsLocallySmoothRestriction (LL N) B) (g : GC N) : IsLocallySmoothRestriction (LL N) (KernelTranslate₂ w g B) := (hB.shL g⁻¹).cm _
theorem Ll_Tg (hB : IsLocallySmoothRestriction (LL N) B) (g : GC N) (Z : M N) (x : GC N) :
    TotalLeftLieDeriv w Z (KernelTranslate₂ w g B) x = CochainIndexRep w g * TotalLeftLieDeriv w (cj g Z) B (g⁻¹ * x) := by
  have a : dL (LL N) (mkZ Z) (fun y => B (g⁻¹ * y)) x = dL (LL N) (mkZ (cj g Z)) B (g⁻¹ * x) := by
    simp only [dL]
    congr 1; funext t
    have := ex_mul_eq_mul_ex_cj g Z t
    have e : g⁻¹ * ((LL N).ex (mkZ Z) t * x) = (LL N).ex (mkZ (cj g Z)) t * (g⁻¹ * x) := by
      have h : (SymmetricComplexGL N).ex (mkZ Z) t = g * (SymmetricComplexGL N).ex (mkZ (cj g Z)) t * g⁻¹ := by rw [← this]; group
      show g⁻¹ * ((SymmetricComplexGL N).ex (mkZ Z) t * x) = (SymmetricComplexGL N).ex (mkZ (cj g Z)) t * (g⁻¹ * x)
      rw [h]; group
    rw [e]
  rw [TotalLeftLieDeriv, TotalLeftLieDeriv, show KernelTranslate₂ w g B = fun y => CochainIndexRep w g * B (g⁻¹ * y) from rfl, dL_const_mul (hB.shL g⁻¹), a, ← Matrix.mul_assoc, dE_mul_cochainIndexRep, mul_sub,
    Matrix.mul_assoc]
theorem cj_I_smul (g : GC N) (Z : M N) : cj g (Complex.I • Z) = Complex.I • cj g Z := by simp [cj]
theorem Lc_T (hB : IsLocallySmoothRestriction (LL N) B) (g : GC N) (Z : M N) (x : GC N) :
    ComplexLinearLeftLieDeriv w Z (KernelTranslate₂ w g B) x = CochainIndexRep w g * ComplexLinearLeftLieDeriv w (cj g Z) B (g⁻¹ * x) := by
  simp only [ComplexLinearLeftLieDeriv, Ll_Tg w hB, cj_I_smul, mul_sub, mul_smul_comm]
theorem cj_Yv_eq_sum (g : GC N) (i : ιP N) : cj g (HermitianBasisMatrix₂ i) = ∑ l, tau g⁻¹ l i • HermitianBasisMatrix₂ l := by
  have := conj_exp g⁻¹ i
  rw [inv_inv] at this
  exact this
theorem e_E (g : GC N) (i : ιP N) : e1 i * CochainIndexRep w g = CochainIndexRep w g * ∑ m, tau g⁻¹ m i • e1 (δ := δ) m := by
  have a := E_e (w := w) g⁻¹ i
  have b : CochainIndexRep w g * CochainIndexRep w g⁻¹ = 1 := by rw [← cochainIndexRep_mul, mul_inv_cancel, cochainIndexRep_one]
  have c : CochainIndexRep w g⁻¹ * CochainIndexRep w g = 1 := by rw [← cochainIndexRep_mul, inv_mul_cancel, cochainIndexRep_one]
  calc e1 i * CochainIndexRep w g = CochainIndexRep w g * (CochainIndexRep w g⁻¹ * e1 i) * CochainIndexRep w g := by
        rw [← Matrix.mul_assoc, b, Matrix.one_mul]
    _ = _ := by
        rw [a, Matrix.mul_assoc]; congr 1
        simp only [Finset.sum_mul, smul_mul_assoc, Matrix.mul_assoc, c, Matrix.mul_one]
theorem Lt_T (hB : IsLocallySmoothRestriction (LL N) B) (g : GC N) (x : GC N) : HolomorphicKernelDifferential w (KernelTranslate₂ w g B) x = CochainIndexRep w g * HolomorphicKernelDifferential w B (g⁻¹ * x) := by
  have a : ∑ i, e1 (δ := δ) i * ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ i) (KernelTranslate₂ w g B) x = CochainIndexRep w g * ∑ m, e1 m * ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ m) B (g⁻¹ * x) := by
    have o : ∀ m l, ∑ i, tau g⁻¹ m i * tau g⁻¹ l i = if m = l then 1 else 0 := fun m l => by
      simpa [mul_apply, one_apply] using congrFun (congrFun (tau_mul_transpose g⁻¹) m) l
    have t : ∀ i, e1 (δ := δ) i * ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ i) (KernelTranslate₂ w g B) x =
        CochainIndexRep w g * ∑ m, ∑ l, (tau g⁻¹ m i * tau g⁻¹ l i) • (e1 m * ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ l) B (g⁻¹ * x)) := fun i => by
      rw [Lc_T w hB, cj_Yv_eq_sum, Lc_sum w hB, ← Matrix.mul_assoc, e_E, Matrix.mul_assoc]
      congr 1
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]
    simp only [t, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, o, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [HolomorphicKernelDifferential, a, mul_sub]
  congr 1
  simp only [KernelTranslate₂]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  show (BB * CochainIndexRep w g) * _ = _
  rw [show BB * CochainIndexRep w g = CochainIndexRep w g * BB from B_E g]
theorem DRk_kernelTranslate (hB : IsLocallySmoothRestriction (LL N) B) (g : GC N) (x : GC N) : DRk w (KernelTranslate₂ w g B) x = CochainIndexRep w g * DRk w B (g⁻¹ * x) := by
  simp only [DRk, Finset.mul_sum, mul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show KernelTranslate₂ w g B = fun y => CochainIndexRep w g * B (g⁻¹ * y) from rfl, dR_const_mul (hB.shL g⁻¹), ← dR_mul_left, Matrix.mul_assoc, Matrix.mul_assoc]
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {A B B' : GC N → CochainMatrix N δ}
def HermitianOfCoords (c : ιP N → ℝ) : M N := ∑ i, (c i : ℂ) • HermitianBasisMatrix₂ i
def ic (c : ιP N → ℝ) : CochainMatrix N δ := ∑ i, (c i : ℂ) • io i
theorem Ym_hermitian (c : ιP N → ℝ) : (HermitianOfCoords c)ᴴ = HermitianOfCoords c := by
  simp [HermitianOfCoords, conjTranspose_sum, conjTranspose_smul, hermitian_conjTranspose_Yv]
theorem iYm_skew (c : ιP N → ℝ) : (Complex.I • HermitianOfCoords c)ᴴ = -(Complex.I • HermitianOfCoords c) := by
  rw [conjTranspose_smul, Ym_hermitian]; simp
theorem Lt_add (hB : IsLocallySmoothRestriction (LL N) B) (hB' : IsLocallySmoothRestriction (LL N) B') (x : GC N) :
    HolomorphicKernelDifferential w (fun y => B y + B' y) x = HolomorphicKernelDifferential w B x + HolomorphicKernelDifferential w B' x := by
  simp only [HolomorphicKernelDifferential, ComplexLinearLeftLieDeriv, TotalLeftLieDeriv, differential_linear hB hB', mul_add, Finset.sum_add_distrib, smul_add, smul_sub, mul_sub, Finset.sum_sub_distrib, mul_smul_comm]
  abel
theorem Lt_smul (hB : IsLocallySmoothRestriction (LL N) B) (c : ℂ) (x : GC N) : HolomorphicKernelDifferential w (fun y => c • B y) x = c • HolomorphicKernelDifferential w B x := by
  have d : ∀ Z, dL (LL N) Z (fun y => c • B y) x = c • dL (LL N) Z B x := fun Z => ((hB.hL Z x).const_smul c).deriv
  simp only [HolomorphicKernelDifferential, ComplexLinearLeftLieDeriv, TotalLeftLieDeriv, d, mul_smul_comm, mul_sub, smul_sub, Finset.smul_sum, smul_comm c Complex.I]
theorem Lt_zero (x : GC N) : HolomorphicKernelDifferential w (fun _ => (0 : CochainMatrix N δ)) x = 0 := by
  have d : ∀ Z, dL (LL N) Z (fun _ => (0 : CochainMatrix N δ)) x = 0 := fun Z => by simp [dL]
  simp [HolomorphicKernelDifferential, ComplexLinearLeftLieDeriv, TotalLeftLieDeriv, d]
theorem smooth_const_smul (hB : IsLocallySmoothRestriction (LL N) B) (c : ℂ) : IsLocallySmoothRestriction (LL N) fun y => c • B y := fun x => by
  obtain ⟨F, a, b⟩ := hB x
  exact ⟨fun M => c • F M, a.const_smul c, b.mono fun y e => by show c • B y = _; rw [e]⟩
theorem Lt_ic_mul_eq_sum (hA : IsLocallySmoothRestriction (LL N) A) (c : ιP N → ℝ) (x : GC N) :
    HolomorphicKernelDifferential w (fun y => ic c * A y) x = ∑ j, (c j : ℂ) • HolomorphicKernelDifferential w (fun y => io j * A y) x := by
  have s : ∀ s : Finset (ιP N), IsLocallySmoothRestriction (LL N) (fun y => (∑ j ∈ s, (c j : ℂ) • io j : CochainMatrix N δ) * A y) ∧
      HolomorphicKernelDifferential w (fun y => (∑ j ∈ s, (c j : ℂ) • io j : CochainMatrix N δ) * A y) x = ∑ j ∈ s, (c j : ℂ) • HolomorphicKernelDifferential w (fun y => io j * A y) x := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using ⟨smooth_const_lieGroup 0, Lt_zero w x⟩
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, add_mul, smul_mul_assoc]
      have h1 : IsLocallySmoothRestriction (LL N) fun y => (c a : ℂ) • (io a * A y) := smooth_const_smul (hA.cm _) _
      exact ⟨h1.add ih.1, by rw [Lt_add w h1 ih.1, Lt_smul w (hA.cm _), ih.2]⟩
  exact (s _).2
theorem Ll_pointwise_homotopy_identity (h : Chain w A) (c : ιP N → ℝ) (u : GC N) :
    TotalLeftLieDeriv w (HermitianOfCoords c) A u = HolomorphicKernelDifferential w (fun y => ic c * A y) u + ic c * DRk w A u := by
  have hA := h.1.s
  have hl := h.1.eqL
  have e : TotalLeftLieDeriv w (HermitianOfCoords c) A u = ComplexLinearLeftLieDeriv w (HermitianOfCoords c) A u := by rw [ComplexLinearLeftLieDeriv, Ll_eq_zero_of_skewHermitian w hA hl (iYm_skew c)]; simp
  have d : HolomorphicKernelDifferential w A u = DRk w A u := by rw [Lt_eq w hA hl, chain_eq h]
  rw [e, HermitianOfCoords, Lc_sum w hA, Lt_ic_mul_eq_sum w hA]
  simp only [← cartan_formula_Lt_io w hA, smul_add, Finset.sum_add_distrib, d, ic, Finset.sum_mul, smul_mul_assoc]
theorem dR_EE_eq_EE_mul_dE (Z : (SymmetricComplexGL N).g) (g : GC N) : rightLieDerivative₂ (LL N) Z (CochainIndexRep w) g = CochainIndexRep w g * dE w Z := by
  ext P Q
  have a := hdE ((smooth_EE₂ w).hR Z g) P Q
  have b : HasDerivAt (fun t => (CochainIndexRep w g * CochainIndexRep w ((SymmetricComplexGL N).ex Z t)) P Q) ((CochainIndexRep w g * dE w Z) P Q) 0 := by
    simp only [mul_apply]
    exact HasDerivAt.fun_sum fun c _ => (hasDerivAt_EE_ex w _ c Q).const_mul _
  simp only [← cochainIndexRep_mul] at b
  exact a.unique b
theorem hasDerivAt_cochainIndexRep_mul_translate (hA : IsLocallySmoothRestriction (LL N) A) (Z : M N) (g x : GC N) :
    HasDerivAt (fun s => CochainIndexRep w (g * (SymmetricComplexGL N).ex (mkZ Z) s) * A ((g * (SymmetricComplexGL N).ex (mkZ Z) s)⁻¹ * x))
      (CochainIndexRep w g * TotalLeftLieDeriv w Z A (g⁻¹ * x)) 0 := by
  have e0 : (SymmetricComplexGL N).ex (mkZ Z) 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero _
  have h1 := (smooth_EE₂ w).hR (mkZ Z) g
  have h2 : HasDerivAt (fun s => A ((SymmetricComplexGL N).ex (mkZ Z) (-s) * (g⁻¹ * x))) (-dL (LL N) (mkZ Z) A (g⁻¹ * x)) 0 := by
    have a := hA.hL (mkZ Z) (g⁻¹ * x)
    have a' : HasDerivAt (fun t => A ((SymmetricComplexGL N).ex (mkZ Z) t * (g⁻¹ * x))) (dL (LL N) (mkZ Z) A (g⁻¹ * x)) (-(0 : ℝ)) := by
      rw [neg_zero]; exact a
    have b := a'.scomp (0 : ℝ) (hasDerivAt_neg 0)
    simp at b
    exact b
  have h3 := h1.mul h2
  have e : ∀ s, ((g * (SymmetricComplexGL N).ex (mkZ Z) s)⁻¹ * x) = (SymmetricComplexGL N).ex (mkZ Z) (-s) * (g⁻¹ * x) := fun s => by
    rw [_root_.mul_inv_rev, mul_assoc, ex_neg' (L := LL N)]
  simp only [e]
  refine h3.congr_deriv ?_
  have e1' : (SymmetricComplexGL N).ex (mkZ Z) (-0) = 1 := by simpa using e0
  rw [e1', show (LL N).ex (mkZ Z) 0 = 1 from e0]
  simp only [one_mul, mul_one, dR_EE_eq_EE_mul_dE w, TotalLeftLieDeriv]
  rw [mul_sub, Matrix.mul_assoc, mul_neg, sub_eq_add_neg]
theorem cont_ex (Z : M N) : Continuous fun t => (SymmetricComplexGL N).ex (mkZ Z) t := (LL N).ex_cont _
theorem smooth_Ll (hA : IsLocallySmoothRestriction (LL N) A) (Z : M N) : IsLocallySmoothRestriction (LL N) (TotalLeftLieDeriv w Z A) := (hA.cm _).sub (hA.dL _)
theorem kernelTranslate_sub_eq_integral (hA : IsLocallySmoothRestriction (LL N) A) (Z : M N) (x : GC N) : KernelTranslate₂ w ((SymmetricComplexGL N).ex (mkZ Z) 1) A x - A x =
    ∫ t in (0 : ℝ)..1, KernelTranslate₂ w ((SymmetricComplexGL N).ex (mkZ Z) t) (TotalLeftLieDeriv w Z A) x := by
  have hd : ∀ t, HasDerivAt (fun t => KernelTranslate₂ w ((SymmetricComplexGL N).ex (mkZ Z) t) A x) (KernelTranslate₂ w ((SymmetricComplexGL N).ex (mkZ Z) t) (TotalLeftLieDeriv w Z A) x) t := fun t => by
    have a := hasDerivAt_cochainIndexRep_mul_translate w hA Z ((SymmetricComplexGL N).ex (mkZ Z) t) x
    have a' : HasDerivAt (fun s => CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ Z) t * (SymmetricComplexGL N).ex (mkZ Z) s) * A (((SymmetricComplexGL N).ex (mkZ Z) t * (SymmetricComplexGL N).ex (mkZ Z) s)⁻¹ * x))
      (CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ Z) t) * TotalLeftLieDeriv w Z A (((SymmetricComplexGL N).ex (mkZ Z) t)⁻¹ * x)) (t - t) := by rw [sub_self]; exact a
    have b := a'.comp_sub_const t t
    have e : ∀ τ, (SymmetricComplexGL N).ex (mkZ Z) t * (SymmetricComplexGL N).ex (mkZ Z) (τ - t) = (SymmetricComplexGL N).ex (mkZ Z) τ := fun τ => by
      rw [show (SymmetricComplexGL N).ex (mkZ Z) t * (SymmetricComplexGL N).ex (mkZ Z) (τ - t) = (LL N).ex (mkZ Z) t * (LL N).ex (mkZ Z) (τ - t) from rfl, ← (LL N).ex_add]
      congr 1; ring
    simp only [e] at b
    exact b
  have c : Continuous fun t => KernelTranslate₂ w ((SymmetricComplexGL N).ex (mkZ Z) t) (TotalLeftLieDeriv w Z A) x :=
    ((smooth_EE₂ w).cont.comp (cont_ex Z)).mul ((smooth_Ll w hA Z).cont.comp (((cont_ex Z).inv).mul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (c.intervalIntegrable _ _)]
  have e0 : (SymmetricComplexGL N).ex (mkZ Z) 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero _
  simp [KernelTranslate₂, e0, cochainIndexRep_one]
theorem T_pol (hl : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, A (g * x) = kA w g * A x) {κ : GC N} (hκ : κ ∈ (SymmetricComplexGL N).K) (g x : GC N) :
    CochainIndexRep w (g * κ) * A ((g * κ)⁻¹ * x) = KernelTranslate₂ w g A x := by
  have h' : κ⁻¹ ∈ (SymmetricComplexGL N).K := inv_mem hκ
  rw [_root_.mul_inv_rev, mul_assoc, hl _ h', ← cochainIndexRep_eq_kA w h', cochainIndexRep_mul, KernelTranslate₂, Matrix.mul_assoc, ← Matrix.mul_assoc (CochainIndexRep w κ), ← cochainIndexRep_mul, mul_inv_cancel,
    cochainIndexRep_one, Matrix.one_mul]
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {A : GC N → CochainMatrix N δ}
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
  (ν : Measure Z) [IsLocallyFiniteMeasure ν] {m : Z → CochainMatrix N δ} {g : Z → GC N}
def lm (a : CochainMatrix N δ) : CochainMatrix N δ →L[ℝ] CochainMatrix N δ := ContinuousLinearMap.mul ℝ (CochainMatrix N δ) a
theorem lm_ap (a b : CochainMatrix N δ) : lm a b = a * b := rfl
def rm' (a : CochainMatrix N δ) : CochainMatrix N δ →L[ℝ] CochainMatrix N δ := (ContinuousLinearMap.mul ℝ (CochainMatrix N δ)).flip a
theorem lm_c (hm : Continuous m) : Continuous fun z => lm (m z) := (ContinuousLinearMap.mul ℝ (CochainMatrix N δ)).continuous.comp hm
theorem lm_cs (cm : HasCompactSupport m) : HasCompactSupport fun z => lm (m z) :=
  HasCompactSupport.intro cm.isCompact fun z hz => by
    have : m z = 0 := image_eq_zero_of_notMem_tsupport hz
    ext1 b; simp [lm_ap, this]
def hI (m : Z → CochainMatrix N δ) (g : Z → GC N) (A : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := ∫ z, m z * A (g z * x * 1) ∂ν
def IntegrandKernel (m : Z → CochainMatrix N δ) (g : Z → GC N) (A : GC N → CochainMatrix N δ) (z : Z) (x : GC N) : CochainMatrix N δ := m z * A (g z * x * 1)
variable {ν}
theorem smooth_hI (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) : IsLocallySmoothRestriction (LL N) (hI ν m g A) :=
  hA.par ν (lm_c hm) (lm_cs cm) hg continuous_const
theorem smooth_Kz (hA : IsLocallySmoothRestriction (LL N) A) (z : Z) : IsLocallySmoothRestriction (LL N) (IntegrandKernel m g A z) := (hA.shift (g z) 1).cm _
theorem dL_comp_mul_eq_dR_cj (hA : IsLocallySmoothRestriction (LL N) A) (W : M N) (u x : GC N) :
    dL (LL N) (mkZ W) (fun y => A (u * y * 1)) x = rightLieDerivative₂ (LL N) (mkZ (cj x W)) A (u * x * 1) := by
  simp only [dL, rightLieDerivative₂, mul_one]
  congr 1; funext t
  show A (u * ((SymmetricComplexGL N).ex (mkZ W) t * x)) = A (u * x * (SymmetricComplexGL N).ex (mkZ (cj x W)) t)
  rw [ex_mul_eq_mul_ex_cj, mul_assoc]
theorem dR_comp_mul_left (hA : IsLocallySmoothRestriction (LL N) A) (W : (SymmetricComplexGL N).g) (u x : GC N) :
    rightLieDerivative₂ (LL N) W (fun y => A (u * y * 1)) x = rightLieDerivative₂ (LL N) W A (u * x * 1) := by
  simp only [rightLieDerivative₂, mul_one, mul_assoc]
theorem Ll_Kz_eq_sub (hA : IsLocallySmoothRestriction (LL N) A) (W : M N) (z : Z) (x : GC N) : TotalLeftLieDeriv w W (IntegrandKernel m g A z) x =
    dE w (mkZ W) * (m z * A (g z * x * 1)) - m z * rightLieDerivative₂ (LL N) (mkZ (cj x W)) A (g z * x * 1) := by
  rw [TotalLeftLieDeriv, show IntegrandKernel m g A z = fun y => m z * A (g z * y * 1) from rfl, dL_const_mul (hA.shift (g z) 1), dL_comp_mul_eq_dR_cj hA]
theorem int_z {V : Type} [NormedAddCommGroup V] {F : Z → V} (hF : Continuous F) (cm : HasCompactSupport m) (hz : ∀ z, m z = 0 → F z = 0) :
    Integrable F ν :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.intro cm.isCompact fun z h => hz z (image_eq_zero_of_notMem_tsupport h))
section ig
variable {f f' : Z → CochainMatrix N δ}
theorem integral_sub_of_IG (a : IsIntegrableFunction f ν) (b : IsIntegrableFunction f' ν) : ∫ z, (f z - f' z) ∂ν = ∫ z, f z ∂ν - ∫ z, f' z ∂ν := integral_sub a b
theorem integral_add_of_IG (a : IsIntegrableFunction f ν) (b : IsIntegrableFunction f' ν) : ∫ z, (f z + f' z) ∂ν = ∫ z, f z ∂ν + ∫ z, f' z ∂ν := integral_add a b
theorem integral_const_smul_cochainMatrix (c : ℂ) : ∫ z, c • f z ∂ν = c • ∫ z, f z ∂ν := integral_smul c f
theorem integral_const_mul_of_IG (C : CochainMatrix N δ) (a : IsIntegrableFunction f ν) : ∫ z, C * f z ∂ν = C * ∫ z, f z ∂ν := (lm C).integral_comp_comm a
theorem integral_mul_const_of_IG (C : CochainMatrix N δ) (a : IsIntegrableFunction f ν) : ∫ z, f z * C ∂ν = (∫ z, f z ∂ν) * C := (rm' C).integral_comp_comm a
theorem integral_finset_sum_of_IG {J : Type} (s : Finset J) {F : J → Z → CochainMatrix N δ} (a : ∀ i, IsIntegrableFunction (F i) ν) : ∫ z, ∑ i ∈ s, F i z ∂ν = ∑ i ∈ s, ∫ z, F i z ∂ν :=
  integral_finsetSum s fun i _ => a i
theorem IG_fun_sub (a : IsIntegrableFunction f ν) (b : IsIntegrableFunction f' ν) : IsIntegrableFunction (fun z => f z - f' z) ν := Integrable.sub a b
theorem IG_fun_add (a : IsIntegrableFunction f ν) (b : IsIntegrableFunction f' ν) : IsIntegrableFunction (fun z => f z + f' z) ν := Integrable.add a b
theorem IG_const_smul (c : ℂ) (a : IsIntegrableFunction f ν) : IsIntegrableFunction (fun z => c • f z) ν := Integrable.smul c a
theorem IG_const_mul₂ (C : CochainMatrix N δ) (a : IsIntegrableFunction f ν) : IsIntegrableFunction (fun z => C * f z) ν := (lm C).integrable_comp a
theorem IG_mul_const₂ (C : CochainMatrix N δ) (a : IsIntegrableFunction f ν) : IsIntegrableFunction (fun z => f z * C) ν := (rm' C).integrable_comp a
theorem IG_finset_sum {J : Type} (s : Finset J) {F : J → Z → CochainMatrix N δ} (a : ∀ i, IsIntegrableFunction (F i) ν) : IsIntegrableFunction (fun z => ∑ i ∈ s, F i z) ν :=
  integrable_finsetSum s fun i _ => a i
end ig
theorem c_A (hA : IsLocallySmoothRestriction (LL N) A) (hg : Continuous g) (x : GC N) : Continuous fun z => A (g z * x * 1) :=
  hA.cont.comp ((hg.mul continuous_const).mul continuous_const)
theorem continuous_dR_translate (hA : IsLocallySmoothRestriction (LL N) A) (hg : Continuous g) (W) (x : GC N) : Continuous fun z => rightLieDerivative₂ (LL N) W A (g z * x * 1) :=
  (hA.smooth_rightLieDerivative W).cont.comp ((hg.mul continuous_const).mul continuous_const)
theorem i_K (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) (x : GC N) : IsIntegrableFunction (fun z => IntegrandKernel m g A z x) ν :=
  int_z (hm.mul (c_A hA hg x)) cm fun z e => by simp [IntegrandKernel, e]
theorem IG_mul_dR_translate (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) (W) (x : GC N) :
    IsIntegrableFunction (fun z => m z * rightLieDerivative₂ (LL N) W A (g z * x * 1)) ν := int_z (hm.mul (continuous_dR_translate hA hg _ x)) cm fun z e => by simp [e]
theorem IG_totalLeftLieDeriv_integrandKernel (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) (W : M N) (x : GC N) :
    IsIntegrableFunction (fun z => TotalLeftLieDeriv w W (IntegrandKernel m g A z) x) ν := by
  have i0 : IsIntegrableFunction (fun z => m z * A (g z * x * 1)) ν := i_K hA hm cm hg x
  simp only [Ll_Kz_eq_sub w hA]
  exact IG_fun_sub (IG_const_mul₂ _ i0) (IG_mul_dR_translate hA hm cm hg _ x)
theorem Ll_hI_eq_integral (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) (W : M N) (x : GC N) :
    TotalLeftLieDeriv w W (hI ν m g A) x = ∫ z, TotalLeftLieDeriv w W (IntegrandKernel m g A z) x ∂ν := by
  have a := hA.par_L ν (lm_c hm) (lm_cs cm) hg (continuous_const (y := (1 : GC N))) (mkZ W) x
  simp only [dL_comp_mul_eq_dR_cj hA] at a
  have i0 : IsIntegrableFunction (fun z => m z * A (g z * x * 1)) ν := i_K hA hm cm hg x
  simp only [Ll_Kz_eq_sub w hA]
  rw [integral_sub_of_IG (IG_const_mul₂ _ i0) (IG_mul_dR_translate hA hm cm hg _ x), integral_const_mul_of_IG _ i0, TotalLeftLieDeriv]
  exact congrArg (fun T => dE w (mkZ W) * hI ν m g A x - T) a
theorem i_Lc (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) (W : M N) (x : GC N) :
    IsIntegrableFunction (fun z => ComplexLinearLeftLieDeriv w W (IntegrandKernel m g A z) x) ν :=
  IG_fun_sub (IG_totalLeftLieDeriv_integrandKernel w hA hm cm hg W x) (IG_const_smul _ (IG_totalLeftLieDeriv_integrandKernel w hA hm cm hg _ x))
theorem Lc_int (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) (W : M N) (x : GC N) :
    ComplexLinearLeftLieDeriv w W (hI ν m g A) x = ∫ z, ComplexLinearLeftLieDeriv w W (IntegrandKernel m g A z) x ∂ν := by
  simp only [ComplexLinearLeftLieDeriv]
  rw [integral_sub_of_IG (IG_totalLeftLieDeriv_integrandKernel w hA hm cm hg W x) (IG_const_smul _ (IG_totalLeftLieDeriv_integrandKernel w hA hm cm hg _ x)), integral_const_smul_cochainMatrix, Ll_hI_eq_integral w hA hm cm hg, Ll_hI_eq_integral w hA hm cm hg]
theorem Lt_int (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) (x : GC N) :
    HolomorphicKernelDifferential w (hI ν m g A) x = ∫ z, HolomorphicKernelDifferential w (IntegrandKernel m g A z) x ∂ν := by
  have i1 := i_K (ν := ν) hA hm cm hg x
  have i2 : ∀ i, IsIntegrableFunction (fun z => e1 (δ := δ) i * ComplexLinearLeftLieDeriv w (HermitianBasisMatrix₂ i) (IntegrandKernel m g A z) x) ν := fun i => IG_const_mul₂ _ (i_Lc w hA hm cm hg _ x)
  simp only [HolomorphicKernelDifferential]
  rw [integral_sub_of_IG (IG_finset_sum _ i2) (IG_const_mul₂ _ i1), integral_finset_sum_of_IG _ i2, integral_const_mul_of_IG _ i1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Lc_int w hA hm cm hg, integral_const_mul_of_IG _ (i_Lc w hA hm cm hg _ x)]
theorem DRk_hI_eq_integral (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) (x : GC N) :
    DRk w (hI ν m g A) x = ∫ z, DRk w (IntegrandKernel m g A z) x ∂ν := by
  have i1 := i_K (ν := ν) hA hm cm hg x
  have d : ∀ (W : (SymmetricComplexGL N).g) z, rightLieDerivative₂ (LL N) W (IntegrandKernel m g A z) x = m z * rightLieDerivative₂ (LL N) W A (g z * x * 1) := fun W z => by
    rw [show IntegrandKernel m g A z = fun y => m z * A (g z * y * 1) from rfl, dR_const_mul (hA.shift (g z) 1), dR_comp_mul_left hA]
  have i2 : ∀ W : (SymmetricComplexGL N).g, IsIntegrableFunction (fun z => rightLieDerivative₂ (LL N) W (IntegrandKernel m g A z) x) ν := fun W => by
    simp only [d]; exact IG_mul_dR_translate hA hm cm hg _ x
  have a : ∀ W : (SymmetricComplexGL N).g, rightLieDerivative₂ (LL N) W (hI ν m g A) x = ∫ z, rightLieDerivative₂ (LL N) W (IntegrandKernel m g A z) x ∂ν := fun W => by
    have a := hA.par_R ν (lm_c hm) (lm_cs cm) hg (continuous_const (y := (1 : GC N))) W x
    simp only [dR_comp_mul_left hA] at a
    simp only [d]; exact a
  have i3 : ∀ i, IsIntegrableFunction (fun z => rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) (IntegrandKernel m g A z) x * (-e1 i : CochainMatrix N δ) + IntegrandKernel m g A z x * eW w i) ν := fun i =>
    IG_fun_add (IG_mul_const₂ _ (i2 _)) (IG_mul_const₂ _ i1)
  simp only [DRk]
  rw [integral_finset_sum_of_IG _ i3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add_of_IG (IG_mul_const₂ _ (i2 _)) (IG_mul_const₂ _ i1), integral_mul_const_of_IG _ (i2 _), integral_mul_const_of_IG _ i1, a]
  rfl
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy
variable {N : ℕ}
def qf (y : GC N) : ℝ := (y.val * y.valᴴ).trace.re + (((y⁻¹).val)ᴴ * (y⁻¹).val).trace.re - 2 * N
def ContinuousPolarCoordinates (N : ℕ) : Prop := ∃ cY : GC N → ιP N → ℝ, Continuous cY ∧
  (∀ y, ∃ κ ∈ (SymmetricComplexGL N).K, y = (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (cY y))) 1 * κ) ∧
  (∀ κ ∈ (SymmetricComplexGL N).K, ∀ y, HermitianOfCoords (cY (κ * y * κ⁻¹)) = κ.val * HermitianOfCoords (cY y) * (κ⁻¹).val) ∧
  ∀ y, 4 * ∑ i, (cY y i) ^ 2 ≤ qf y
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ}
def ExistsBumpAtSmallScale (N : ℕ) : Prop := ∀ (μ : Measure (GC N)), μ.IsHaarMeasure → ∃ C s₀ : ℝ, 0 < C ∧ 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ →
  ∃ φ : GC N → ℝ, BK (fun x => (φ x : ℂ)) ∧ (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x ∂μ = 1 ∧ (∀ x, φ x⁻¹ = φ x) ∧
    (∀ x, φ x ≠ 0 → qf x ≤ s ^ 2) ∧ (∀ i, ∫ x, |dL (LL N) ((SymmetricComplexGL N).Y i) φ x| ∂μ ≤ C / s) ∧
    ∀ i, ∫ x, |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x| ∂μ ≤ C / s ^ 2
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.RingValuedConvolution
open UnitaryBaseChange
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} (μ : Measure (GC N)) [μ.IsHaarMeasure]
  {A B : GC N → CochainMatrix N δ} (π : UnitaryContinuousRep (GC N))
theorem ent_cs (a : Ker w A) (P Q) : HasCompactSupport fun x => A x P Q := a.cs.comp_left (g := fun M : CochainMatrix N δ => M P Q) rfl
theorem opF_convK (a : Ker w A) (b : Ker w B) (c : CH π δ) : opF μ π (kernelConvolution₂ μ A B) c = opF μ π A (opF μ π B c) := by
  ext p
  show ∫ x, ∑ q, kernelConvolution₂ μ A B x p q • π.ρ x (c q) ∂μ =
    ∫ y, ∑ r, A y p r • π.ρ y (∫ z, ∑ q, B z r q • π.ρ z (c q) ∂μ) ∂μ
  have cA := BumpSmoothing.ker_cont a
  have cB := BumpSmoothing.ker_cont b
  have cv : ∀ q, Continuous fun x => π.ρ x (c q) := fun q => π.cont _
  have kL : ∀ (y x : GC N) r q, Continuous fun z : GC N => B (y⁻¹ * z) r q := fun y x r q => (cB r q).comp (by fun_prop)
  have i1 : ∀ x r q, Integrable (fun y => A y p r * B (y⁻¹ * x) r q) μ := fun x r q =>
    c_int ((cA p r).mul ((cB r q).comp (continuous_inv.mul continuous_const))) (ent_cs a p r).mul_right
  have i2 : ∀ y r q, Integrable (fun x => B (y⁻¹ * x) r q • π.ρ x (c q)) μ := fun y r q =>
    c_int (((cB r q).comp (continuous_const.mul continuous_id)).smul (cv q))
      (((ent_cs b r q).comp_homeomorph (Homeomorph.mulLeft y⁻¹)).smul_right)
  have eL : ∀ x, ∑ q, kernelConvolution₂ μ A B x p q • π.ρ x (c q) =
      ∫ y, ∑ r, ∑ q, (A y p r * B (y⁻¹ * x) r q) • π.ρ x (c q) ∂μ := fun x => by
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun q _ => (i1 x r q).smul_const _]
    simp only [integral_finsetSum _ fun q _ => (i1 x _ q).smul_const _, integral_smul_const]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    show ∫ y, ∑ r, A y p r * B (y⁻¹ * x) r q ∂μ = _
    exact integral_finsetSum _ fun r _ => i1 x r q
  have eR : ∀ y, ∑ r, A y p r • π.ρ y (∫ z, ∑ q, B z r q • π.ρ z (c q) ∂μ) =
      ∫ x, ∑ r, ∑ q, (A y p r * B (y⁻¹ * x) r q) • π.ρ x (c q) ∂μ := fun y => by
    have i3 : ∀ r q, Integrable (fun x => (A y p r * B (y⁻¹ * x) r q) • π.ρ x (c q)) μ := fun r q => by
      refine ((i2 y r q).smul (A y p r)).congr (.of_forall fun x => ?_)
      simp [mul_smul]
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun q _ => i3 r q]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← π.L_apply, ← (π.L y).integral_comp_comm (BumpSmoothing.fint π μ b c r),
      ← integral_mul_left_eq_self (fun z => π.L y (∑ q, B z r q • π.ρ z (c q))) y⁻¹, ← integral_smul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [map_sum, map_smul, UnitaryContinuousRep.L_apply, ← π.mul, mul_inv_cancel_left, Finset.smul_sum, smul_smul]
  simp only [eL, eR]
  refine integral_integral_swap_of_hasCompactSupport
    (f := fun x y => ∑ r, ∑ q, (A y p r * B (y⁻¹ * x) r q) • π.ρ x (c q)) ?_ ?_
  · refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun q _ => ?_
    exact (((cA p r).comp continuous_snd).mul ((cB r q).comp (continuous_snd.inv.mul continuous_fst))).smul
      ((cv q).comp continuous_fst)
  · refine HasCompactSupport.intro ((a.cs.isCompact.mul b.cs.isCompact).prod a.cs.isCompact) fun u hu => ?_
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : u.2 ∈ tsupport A
    · have h2 : u.2⁻¹ * u.1 ∉ tsupport B := fun h2 => hu ⟨⟨u.2, h1, _, h2, by simp⟩, h1⟩
      simp [image_eq_zero_of_notMem_tsupport h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]
theorem norm_le_sum {E : Type} [NormedAddCommGroup E] {J : Type} [Fintype J] (v : PiLp 2 fun _ : J => E) : ‖v‖ ≤ ∑ p, ‖v p‖ := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
theorem norm_opF_le (a : Ker w A) (c : CH π δ) : ‖opF μ π A c‖ ≤ L1K μ A * ‖c‖ := by
  have ent : ∀ p, ‖opF μ π A c p‖ ≤ (∑ q, ∫ x, ‖A x p q‖ ∂μ) * ‖c‖ := fun p => by
    show ‖∫ x, ∑ q, A x p q • π.ρ x (c q) ∂μ‖ ≤ _
    rw [integral_finsetSum _ fun q _ => π.op_int (BumpSmoothing.ker_int μ a p q) (c q), Finset.sum_mul]
    refine norm_sum_le_of_le _ fun q _ => (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_smul, LinearIsometryEquiv.norm_map]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le c q) (integral_nonneg fun _ => norm_nonneg _)
  refine (norm_le_sum _).trans ((Finset.sum_le_sum fun p _ => ent p).trans ?_)
  rw [L1K, Finset.sum_mul]
end TwistedTraceFormula.RingValuedConvolution
end
end
section
open Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.HermitianMatrixLog
open UnitaryBaseChange UnitaryBaseChange.Sy
variable {N : ℕ}
theorem spec {Y : M N} (hY : Y.IsHermitian) :
    ∃ W : M N, IsUnit W ∧ Y = W * diagonal (fun j => ((hY.eigenvalues j : ℝ) : ℂ)) * W⁻¹ := by
  refine ⟨hY.eigenvectorUnitary.val, (Unitary.toUnits hY.eigenvectorUnitary).isUnit, ?_⟩
  have h := hY.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have e : (hY.eigenvectorUnitary.val)⁻¹ = star hY.eigenvectorUnitary.val :=
    Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hY.eigenvectorUnitary.2)
  rw [e]; exact h
theorem trace_conj_of_isUnit {W A : M N} (hW : IsUnit W) : (W * A * W⁻¹).trace = A.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hW), Matrix.one_mul]
theorem tr_exp {Y : M N} (hY : Y.IsHermitian) (s : ℝ) :
    (NormedSpace.exp ((s : ℂ) • Y)).trace = ∑ j, ((Real.exp (s * hY.eigenvalues j) : ℝ) : ℂ) := by
  obtain ⟨W, hW, e⟩ := spec hY
  have h : (s : ℂ) • Y = W * diagonal (fun j => ((s * hY.eigenvalues j : ℝ) : ℂ)) * W⁻¹ := by
    have d : diagonal (fun j => ((s * hY.eigenvalues j : ℝ) : ℂ)) =
        (s : ℂ) • diagonal (fun j => ((hY.eigenvalues j : ℝ) : ℂ)) := by
      rw [← diagonal_smul]; congr 1; ext j; simp
    rw [d, Matrix.mul_smul, Matrix.smul_mul, ← e]
  rw [h, Matrix.exp_conj _ _ hW, trace_conj_of_isUnit hW, Matrix.exp_diagonal, trace_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
theorem tr_sq {Y : M N} (hY : Y.IsHermitian) : (Y * Y).trace = ∑ j, ((hY.eigenvalues j ^ 2 : ℝ) : ℂ) := by
  obtain ⟨W, hW, e⟩ := spec hY
  have hd := (isUnit_iff_isUnit_det _).1 hW
  have h : Y * Y = W * diagonal (fun j => ((hY.eigenvalues j ^ 2 : ℝ) : ℂ)) * W⁻¹ := by
    have d : diagonal (fun j => ((hY.eigenvalues j ^ 2 : ℝ) : ℂ)) =
        diagonal (fun j => ((hY.eigenvalues j : ℝ) : ℂ)) * diagonal (fun j => ((hY.eigenvalues j : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]; congr 1; ext j; simp [sq]
    rw [d]
    conv_lhs => rw [e]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hd]
  rw [h, trace_conj_of_isUnit hW, trace_diagonal]
theorem real_ineq (u : ℝ) : 4 * u ^ 2 ≤ Real.exp (2 * u) + Real.exp (-2 * u) - 2 := by
  have h : |u| ≤ Real.sinh |u| := Real.self_le_sinh_iff.2 (abs_nonneg u)
  have h2 : u ^ 2 ≤ Real.sinh u ^ 2 := by
    rw [← sq_abs u, ← sq_abs (Real.sinh u), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have e1 : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e2 : Real.exp (-2 * u) = Real.exp (-u) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have e3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e4 : Real.exp (2 * u) + Real.exp (-2 * u) - 2 = 4 * Real.sinh u ^ 2 := by
    rw [Real.sinh_eq, e1, e2]; linear_combination (2 : ℝ) * e3
  rw [e4]; linarith
theorem bound {Y : M N} (hY : Y.IsHermitian) :
    4 * (Y * Y).trace.re ≤ (NormedSpace.exp (((2 : ℝ) : ℂ) • Y)).trace.re
      + (NormedSpace.exp (((-2 : ℝ) : ℂ) • Y)).trace.re - 2 * N := by
  rw [tr_exp hY, tr_exp hY, tr_sq hY]
  simp only [Complex.re_sum, Complex.ofReal_re]
  have hN : (2 * N : ℝ) = ∑ j : Fin N, (2 : ℝ) := by simp; ring
  rw [hN, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => real_ineq _
end TwistedTraceFormula.ChainKernelAnalysis.HermitianMatrixLog
end
end
section
open Matrix Filter Topology
open scoped Matrix.Norms.Operator ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.HermitianMatrixLog
open UnitaryBaseChange UnitaryBaseChange.Sy
variable {N : ℕ}
theorem posDef_val_mul_conjTranspose (y : GC N) : (y.val * y.valᴴ).PosDef := by
  have h := (PosDef.one (n := Fin N) (R := ℂ)).mul_mul_conjTranspose_same (B := y.val)
    (vecMul_injective_of_isUnit y.isUnit)
  simpa using h
def HalfLogMulConjTranspose (y : GC N) : M N := (1 / 2 : ℂ) • matrixLog₂ (y.val * y.valᴴ)
theorem LY_hermitian (y : GC N) : (HalfLogMulConjTranspose y)ᴴ = HalfLogMulConjTranspose y := by
  rw [HalfLogMulConjTranspose, conjTranspose_smul, mlog_hermitian]; congr 1; simp
theorem two_smul_halfLogMulConjTranspose (y : GC N) : ((2 : ℝ) : ℂ) • HalfLogMulConjTranspose y = matrixLog₂ (y.val * y.valᴴ) := by
  rw [HalfLogMulConjTranspose, smul_smul]; norm_num
theorem exp_two (y : GC N) : NormedSpace.exp (((2 : ℝ) : ℂ) • HalfLogMulConjTranspose y) = y.val * y.valᴴ := by
  rw [two_smul_halfLogMulConjTranspose]; exact exp_matrixLog_of_posDef (posDef_val_mul_conjTranspose y)
def cY (y : GC N) (i : ιP N) : ℝ := (HermitianBasisMatrix₂ i * HalfLogMulConjTranspose y).trace.re
theorem tr_c (y : GC N) (i : ιP N) : (HermitianBasisMatrix₂ i * HalfLogMulConjTranspose y).trace = (cY y i : ℂ) :=
  Complex.ext (by simp [cY]) (by simp [tr_im (hermitian_conjTranspose_Yv i) (LY_hermitian y)])
theorem Ym_cY_eq_LY (y : GC N) : HermitianOfCoords (cY y) = HalfLogMulConjTranspose y := by
  conv_rhs => rw [← comp_h (LY_hermitian y)]
  exact Finset.sum_congr rfl fun i _ => by rw [tr_c]
theorem continuous_cY : Continuous (cY (N := N)) := by
  have c0 : Continuous fun y : GC N => y.val * y.valᴴ :=
    Units.continuous_val.matrix_mul Units.continuous_val.matrix_conjTranspose
  have c1 : Continuous fun y : GC N => matrixLog₂ (y.val * y.valᴴ) :=
    continuousOn_matrixLog.comp_continuous c0 fun y => ⟨(posDef_val_mul_conjTranspose y).isHermitian, (posDef_val_mul_conjTranspose y).isUnit⟩
  have c2 : Continuous (HalfLogMulConjTranspose (N := N)) := (continuous_const_smul (1 / 2 : ℂ)).comp c1
  refine continuous_pi fun i => ?_
  exact Complex.continuous_re.comp (continuous_const.matrix_mul c2).matrix_trace
theorem ex_val (Z : M N) : ((SymmetricComplexGL N).ex (mkZ Z) 1).val = NormedSpace.exp Z := by
  show NormedSpace.exp (((1 : ℝ) : ℂ) • Z) = _
  simp
theorem polar (y : GC N) : ∃ κ ∈ (SymmetricComplexGL N).K, y = (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (cY y))) 1 * κ := by
  rw [Ym_cY_eq_LY]
  set g := (SymmetricComplexGL N).ex (mkZ (HalfLogMulConjTranspose y)) 1 with hg
  have ga : g.val = NormedSpace.exp (HalfLogMulConjTranspose y) := ex_val _
  have gh : g.valᴴ = g.val := by rw [ga, ← Matrix.exp_conjTranspose, LY_hermitian]
  have gs : g.val * g.val = y.val * y.valᴴ := by
    rw [← exp_two, ga, ← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    congr 1; rw [← two_smul ℂ]; norm_num
  have ab : (g⁻¹).val * g.val = 1 := by rw [← Units.val_mul]; simp
  refine ⟨g⁻¹ * y, ?_, by group⟩
  refine AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (mul_eq_one_comm.1 ?_)
  have e1 : g.val * ((g⁻¹).val)ᴴ = 1 := by
    have := congrArg conjTranspose ab
    rwa [conjTranspose_mul, gh, conjTranspose_one] at this
  rw [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc y.val, ← gs,
    Matrix.mul_assoc g.val, e1, Matrix.mul_one, ab]
theorem halfLogMulConjTranspose_conj {κ : GC N} (hκ : κ ∈ (SymmetricComplexGL N).K) (y : GC N) :
    HalfLogMulConjTranspose (κ * y * κ⁻¹) = κ.val * HalfLogMulConjTranspose y * (κ⁻¹).val := by
  have k1 : κ.valᴴ * κ.val = 1 := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hκ
  have k2 : κ.valᴴ = (κ⁻¹).val := by
    have : κ.val * (κ⁻¹).val = 1 := by rw [← Units.val_mul]; simp
    calc κ.valᴴ = κ.valᴴ * (κ.val * (κ⁻¹).val) := by rw [this, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, k1, Matrix.one_mul]
  have k3 : ((κ⁻¹).val)ᴴ = κ.val := by rw [← k2, conjTranspose_conjTranspose]
  have k4 : (κ⁻¹).val * κ.val = 1 := by rw [← Units.val_mul]; simp
  have k5 : (κ⁻¹).val = κ.val⁻¹ := by rw [Matrix.coe_units_inv]
  set m := matrixLog₂ (y.val * y.valᴴ) with hm
  have mh : mᴴ = m := mlog_hermitian _
  have me : NormedSpace.exp m = y.val * y.valᴴ := exp_matrixLog_of_posDef (posDef_val_mul_conjTranspose y)
  have hP : (κ * y * κ⁻¹).val * (κ * y * κ⁻¹).valᴴ = NormedSpace.exp (κ.val * m * (κ⁻¹).val) := by
    rw [k5, Matrix.exp_conj _ _ κ.isUnit, me, ← k5]
    simp only [Units.val_mul, conjTranspose_mul, k3, k2, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (κ⁻¹).val κ.val, k4, Matrix.one_mul]
  have hH : (κ.val * m * (κ⁻¹).val)ᴴ = κ.val * m * (κ⁻¹).val := by
    rw [conjTranspose_mul, conjTranspose_mul, k3, k2, mh, Matrix.mul_assoc]
  rw [HalfLogMulConjTranspose, hP, matrixLog_exp_of_hermitian hH, HalfLogMulConjTranspose, ← hm, Matrix.mul_smul, Matrix.smul_mul]
theorem hermitianOfCoords_cY_conj {κ : GC N} (hκ : κ ∈ (SymmetricComplexGL N).K) (y : GC N) :
    HermitianOfCoords (cY (κ * y * κ⁻¹)) = κ.val * HermitianOfCoords (cY y) * (κ⁻¹).val := by
  rw [Ym_cY_eq_LY, Ym_cY_eq_LY, halfLogMulConjTranspose_conj hκ]
theorem sum_sq (y : GC N) : ∑ i, (cY y i) ^ 2 = (HalfLogMulConjTranspose y * HalfLogMulConjTranspose y).trace.re := by
  conv_rhs => rw [show HalfLogMulConjTranspose y * HalfLogMulConjTranspose y = HermitianOfCoords (cY y) * HalfLogMulConjTranspose y by rw [Ym_cY_eq_LY]]
  rw [HermitianOfCoords, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mul, trace_smul, tr_c, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
theorem inv_eq (y : GC N) :
    ((y⁻¹).val)ᴴ * (y⁻¹).val = NormedSpace.exp (((-2 : ℝ) : ℂ) • HalfLogMulConjTranspose y) := by
  have e : ((-2 : ℝ) : ℂ) • HalfLogMulConjTranspose y = -(((2 : ℝ) : ℂ) • HalfLogMulConjTranspose y) := by simp
  rw [e, Matrix.exp_neg, exp_two]
  symm; apply Matrix.inv_eq_left_inv
  have a : (y⁻¹).val * y.val = 1 := by rw [← Units.val_mul]; simp
  have b : y.valᴴ * ((y⁻¹).val)ᴴ = 1 := by rw [← conjTranspose_mul, a, conjTranspose_one]
  have b' : ((y⁻¹).val)ᴴ * y.valᴴ = 1 := mul_eq_one_comm.1 b
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (y⁻¹).val, a, Matrix.one_mul, b']
theorem bound_q (y : GC N) : 4 * ∑ i, (cY y i) ^ 2 ≤
    (y.val * y.valᴴ).trace.re + (((y⁻¹).val)ᴴ * (y⁻¹).val).trace.re - 2 * N := by
  have hY : (HalfLogMulConjTranspose y).IsHermitian := LY_hermitian y
  rw [sum_sq, inv_eq, ← exp_two]
  exact bound hY
end TwistedTraceFormula.ChainKernelAnalysis.HermitianMatrixLog
end
end
section
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
theorem continuousPolarCoordinates_holds : ∀ N, ContinuousPolarCoordinates N := fun N =>
  ⟨HermitianMatrixLog.cY, HermitianMatrixLog.continuous_cY, HermitianMatrixLog.polar, fun _ hκ y => HermitianMatrixLog.hermitianOfCoords_cY_conj hκ y, HermitianMatrixLog.bound_q⟩
end TwistedTraceFormula.ChainKernelAnalysis
end
end
