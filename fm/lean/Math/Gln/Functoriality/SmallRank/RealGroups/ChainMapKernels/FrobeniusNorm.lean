import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.HermitianBases
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Convolution
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.TwistedDivergence
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Smoothing
section
open Matrix
open scoped Matrix.Norms.Frobenius
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.MatrixFrobeniusNorm
open UnitaryBaseChange.Sy
variable {n : ℕ}
def fn (X : M n) : ℝ := ‖toM.symm X‖
theorem fn_nn (X : M n) : 0 ≤ fn X := norm_nonneg _
theorem fn_sq (X : M n) : fn X ^ 2 = ip X X := by
  rw [fn, ← real_inner_self_eq_norm_sq, inner_eq]; simp
theorem fn_add (X Y : M n) : fn (X + Y) ≤ fn X + fn Y := by
  simp only [fn, map_add]; exact norm_add_le _ _
theorem fn_neg (X : M n) : fn (-X) = fn X := by simp [fn]
theorem fn_sub (X Y : M n) : fn (X - Y) ≤ fn X + fn Y := by
  simp only [fn, map_sub]; exact norm_sub_le _ _
theorem fn_smul (c : ℝ) (X : M n) : fn (c • X) = |c| * fn X := by
  simp only [fn, map_smul, norm_smul, Real.norm_eq_abs]
theorem abs_ip_le_fn_mul_fn (X Y : M n) : |ip X Y| ≤ fn X * fn Y := by
  have := abs_real_inner_le_norm (toM.symm X) (toM.symm Y)
  rwa [inner_eq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
theorem fn_conjTranspose (X : M n) : fn Xᴴ = fn X := by
  have : fn Xᴴ ^ 2 = fn X ^ 2 := by
    rw [fn_sq, fn_sq, ip, ip, conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  exact (sq_eq_sq₀ (fn_nn _) (fn_nn _)).1 this
theorem fn_eq_norm (X : M n) : fn X = ‖X‖ := by
  have : fn X ^ 2 = ‖X‖ ^ 2 := by
    rw [fn_sq, Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    simp only [ip, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re]
  exact (sq_eq_sq₀ (fn_nn _) (norm_nonneg _)).1 this
theorem fn_mul (X Y : M n) : fn (X * Y) ≤ fn X * fn Y := by
  simp only [fn_eq_norm]; exact Matrix.frobenius_norm_mul X Y
theorem fn_eq_zero {X : M n} (h : fn X ≤ 0) : X = 0 := by
  have : toM.symm X = 0 := norm_le_zero_iff.1 h
  simpa using this
theorem net (R ε : ℝ) (hε : 0 < ε) : ∃ t : Finset (M n), (∀ Z ∈ t, Zᴴ = Z ∧ fn Z ≤ R) ∧
    ∀ A : M n, Aᴴ = A → fn A ≤ R → ∃ Z ∈ t, fn (A - Z) < ε := by
  classical
  have hc : IsCompact (Metric.closedBall (0 : E n) R ∩ (hP n : Set (E n))) :=
    (isCompact_closedBall _ _).inter_right (Submodule.closed_of_finiteDimensional _)
  obtain ⟨t, ht, hf, hcov⟩ := hc.finite_cover_balls hε
  refine ⟨hf.toFinset.image toM, fun Z hZ => ?_, fun A hA hR => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hZ
    have := ht (hf.mem_toFinset.1 hx)
    exact ⟨this.2, by simpa [fn] using this.1⟩
  · have hm : toM.symm A ∈ Metric.closedBall (0 : E n) R ∩ (hP n : Set (E n)) :=
      ⟨by simpa [fn] using hR, by show (toM (toM.symm A))ᴴ = _; simpa using hA⟩
    obtain ⟨x, hx, hb⟩ := Set.mem_iUnion₂.1 (hcov hm)
    refine ⟨toM x, Finset.mem_image.2 ⟨x, hf.mem_toFinset.2 hx, rfl⟩, ?_⟩
    simpa [fn, dist_eq_norm] using hb
theorem one_add_bd {Z U X : M n} (h : fn Z ≤ 1 / 2) (e : (1 + Z) * U = X) : fn U ≤ 2 * fn X := by
  have e' : U = X - Z * U := by rw [← e]; noncomm_ring
  have a : fn U ≤ fn X + fn Z * fn U := by
    conv_lhs => rw [e']
    exact (fn_sub _ _).trans (by gcongr; exact fn_mul _ _)
  nlinarith [fn_nn U, fn_nn Z]
theorem one_add_unit {Z : M n} (h : fn Z ≤ 1 / 2) : IsUnit (1 + Z) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro a b hab
  have h0 : (1 + Z) * (of fun i _ => (a - b) i : M n) = 0 := by
    ext i j
    have := congrFun (show (1 + Z) *ᵥ (a - b) = 0 by rw [Matrix.mulVec_sub, hab, sub_self]) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have h1 := one_add_bd h h0
  have h2 : (of fun i _ => (a - b) i : M n) = 0 := fn_eq_zero (by simpa [show fn (0 : M n) = 0 by simp [fn]] using h1)
  funext i
  have := congrFun (congrFun h2 i) i
  simpa [sub_eq_zero] using this
end UnitaryTraceFormula.MatrixFrobeniusNorm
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
open TwistedTraceFormula.ChainKernelIdentities
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} (μ : Measure (GC N)) [μ.IsHaarMeasure]
  {A B : GC N → CochainMatrix N δ}
theorem mul_ent {R R' : ℝ} {M M' : Matrix (Fin N) (Fin N) ℂ} (h : ∀ a b, ‖M a b‖ ≤ Real.exp R) (h' : ∀ a b, ‖M' a b‖ ≤ Real.exp R')
    (a b : Fin N) : ‖(M * M') a b‖ ≤ Real.exp (R + R' + Real.log N + 1) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast a.pos
  have e : Real.exp (R + R' + Real.log N + 1) = N * (Real.exp R * Real.exp R') * Real.exp 1 := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hN]; ring
  have h1 : ‖(M * M') a b‖ ≤ N * (Real.exp R * Real.exp R') := by
    rw [mul_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp R * Real.exp R') fun c _ => ?_).trans (by simp)
    rw [norm_mul]
    exact mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) (Real.exp_pos _).le
  rw [e]
  exact h1.trans (le_mul_of_one_le_right (by positivity) (by simp))
theorem conv_ball {R R' : ℝ} (a : ∀ y, A y ≠ 0 → memExpEntryBall R y) (b : ∀ y, B y ≠ 0 → memExpEntryBall R' y) (y) (h : kernelConvolution₂ μ A B y ≠ 0) :
    memExpEntryBall (R + R' + Real.log N + 1) y := by
  obtain ⟨z, h1, h2⟩ : ∃ z, A z ≠ 0 ∧ B (z⁻¹ * y) ≠ 0 := by
    by_contra c
    push Not at c
    refine h ?_
    ext P Q
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    by_cases e : A z = 0
    · simp [e]
    · simp [c z e]
  obtain ⟨u, rfl⟩ : ∃ u, y = z * u := ⟨z⁻¹ * y, by simp⟩
  have b1 := a _ h1; have b2 := b u (by simpa using h2)
  intro i j
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  exact ⟨mul_ent (fun p q => (b1 p q).1) (fun p q => (b2 p q).1) i j,
    by rw [add_comm R R']; exact mul_ent (fun p q => (b2 p q).2) (fun p q => (b1 p q).2) i j⟩
theorem ee {k : GC N → CochainMatrix N δ} (h : Ker w k) (P Q) : IsLocallySmoothRestriction (LL N) fun x => k x P Q := fun x => h.sm P Q x
theorem ecs {k : GC N → CochainMatrix N δ} (h : Ker w k) (P Q) : HasCompactSupport fun x => k x P Q :=
  h.cs.comp_left (g := fun M : CochainMatrix N δ => M P Q) rfl
theorem convK_entry_eq_sum_cw (a : Ker w A) (b : Ker w B) (x P Q) :
    kernelConvolution₂ μ A B x P Q = ∑ T, cw μ (fun y => A y P T) (fun y => B y T Q) x := by
  rw [convK_apply_eq_cw μ a.s b.s a.cs]
  have := (enC P Q).integral_comp_comm (integrable_mul_translate_inv (μ := μ) a.s b.s a.cs x)
  refine this.symm.trans ?_
  simp only [cw]
  rw [← integral_finsetSum _ fun T _ => integrable_mul_translate_inv (ee a P T) (ee b T Q) (ecs a P T) x]
  rfl
theorem rightDerivWord_convolution {f g : GC N → ℂ} (a : IsLocallySmoothRestriction (LL N) f) (b : IsLocallySmoothRestriction (LL N) g) (cf : HasCompactSupport f) (l) :
    dRw l (cw μ f g) = cw μ f (dRw l g) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    funext x
    show rightLieDerivative₂ (LL N) (bZ c) (dRw l (cw μ f g)) x = cw μ f (rightLieDerivative₂ (LL N) (bZ c) (dRw l g)) x
    rw [ih]; exact dR_convolution a (smooth_wordRightDeriv b l) cf _ x
theorem dRw_sum {T : Type} [Fintype T] {f : T → GC N → ℂ} (hf : ∀ t, IsLocallySmoothRestriction (LL N) (f t)) (l) :
    dRw l (fun y => ∑ t, f t y) = fun x => ∑ t, dRw l (f t) x := by
  simpa using dRw_lin (fun _ => 1) hf 1 l
theorem norm_convolution_le_integral_mul {f g : GC N → ℂ} (a : IsLocallySmoothRestriction (LL N) f) (b : IsLocallySmoothRestriction (LL N) g) (cf : HasCompactSupport f) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (x) :
    ‖cw μ f g x‖ ≤ (∫ y, ‖f y‖ ∂μ) * C := by
  have i : Integrable (fun y => ‖f (x * y)‖ * C) μ := (c_int (a.shL x).cont (cl cf x)).norm.mul_const C
  calc _ ≤ ∫ y, ‖f (x * y) * g y⁻¹‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f (x * y)‖ * C ∂μ := integral_mono (integrable_mul_translate_inv a b cf x).norm i fun y => by
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const, integral_mul_left_eq_self (fun y => ‖f y‖) x]
theorem L1K_nonneg : 0 ≤ L1K μ A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _
theorem sum_integral_norm_le_L1K (P) : ∑ T, ∫ y, ‖A y P T‖ ∂μ ≤ L1K μ A :=
  Finset.single_le_sum (f := fun P => ∑ T, ∫ y, ‖A y P T‖ ∂μ)
    (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _) (Finset.mem_univ P)
theorem CnK_convK_le (a : Ker w A) (b : Ker w B) (r : ℕ) : CnK r (kernelConvolution₂ μ A B) ≤ L1K μ A * CnK r B := by
  have h0 : 0 ≤ L1K μ A * CnK r B := mul_nonneg (L1K_nonneg μ) (kernelDerivativeSupNorm_nonneg r B)
  refine Real.iSup_le (fun P => Real.iSup_le (fun Q => Cn_le_of_norm_dRw_le h0 fun l hl x => ?_) h0) h0
  have e : (fun x => kernelConvolution₂ μ A B x P Q) = fun y => ∑ T, cw μ (fun y => A y P T) (fun y => B y T Q) y :=
    funext fun x => convK_entry_eq_sum_cw μ a b x P Q
  rw [e, dRw_sum fun T => smooth_cw (ee a P T) (ee b T Q) (ecs b T Q)]
  simp only [rightDerivWord_convolution μ (ee a P _) (ee b _ Q) (ecs a P _)]
  have hC : ∀ T y, ‖dRw l (fun y => B y T Q) y‖ ≤ CnK r B := fun T y =>
    (norm_wordRightDeriv_le_derivativeSupNorm (ee b T Q) (ecs b T Q) hl y).trans (derivativeSupNorm_entry_le r B T Q)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun T _ =>
    norm_convolution_le_integral_mul μ (ee a P T) (smooth_wordRightDeriv (ee b T Q) l) (ecs a P T) (hC T) x).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_integral_norm_le_L1K μ P) (kernelDerivativeSupNorm_nonneg r B)
end TwistedTraceFormula.RingValuedConvolution
end
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
theorem kAlg : ∀ N, ChainMapKernelAlgebra (N := N) := fun N δ _ _ w μ hμ => by
  have := hμ
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  refine ⟨fun Φ h => ⟨RingValuedConvolution.chain_tW h, RingValuedConvolution.fk_tW⟩, fun A B a b => RingValuedConvolution.chain_conv μ a b, fun A h a b d =>
    ⟨RingValuedConvolution.ker_conv μ a.1 b, RingValuedConvolution.deg1_convK_of_deg0_of_deg1 μ a.2.1 d, RingValuedConvolution.ker_conv μ b a.1, RingValuedConvolution.deg1_convK_of_deg1_of_deg0 μ d a.2.1, RingValuedConvolution.convK_dK_one_right μ a b, RingValuedConvolution.convK_dK_one_left μ a b⟩,
    fun A B C a b c => RingValuedConvolution.conv_assoc μ a b c, fun A B π c a b => RingValuedConvolution.opF_convK μ π a b c,
    fun A B R R' a b ha hb => RingValuedConvolution.conv_ball μ ha hb, fun A B r a b => RingValuedConvolution.CnK_convK_le μ a b r,
    fun A π c a => RingValuedConvolution.norm_opF_le μ π a c⟩
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology Set
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.KernelL1Norm
open UnitaryBaseChange
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] {f g : G → ℂ}
theorem continuous_uncurry_norm_mul_norm (a : Continuous f) (b : Continuous g) :
    Continuous (Function.uncurry fun x y : G => ‖f y‖ * ‖g (y⁻¹ * x)‖) :=
  (a.comp continuous_snd).norm.mul (b.comp (continuous_snd.inv.mul continuous_fst)).norm
theorem hasCompactSupport_uncurry_norm_mul (cf : HasCompactSupport f) (cg : HasCompactSupport g) :
    HasCompactSupport (Function.uncurry fun x y : G => ‖f y‖ * ‖g (y⁻¹ * x)‖) := by
  refine HasCompactSupport.intro ((cf.isCompact.mul cg.isCompact).prod cf.isCompact) fun p hp => ?_
  by_contra c
  have n1 : f p.2 ≠ 0 := fun e => c (by simp [Function.uncurry, e])
  have n2 : g (p.2⁻¹ * p.1) ≠ 0 := fun e => c (by simp [Function.uncurry, e])
  exact hp ⟨⟨p.2, subset_tsupport _ n1, p.2⁻¹ * p.1, subset_tsupport _ n2, by simp⟩, subset_tsupport _ n1⟩
theorem l1_int (a : Continuous f) (b : Continuous g) (cf : HasCompactSupport f) (cg : HasCompactSupport g) :
    Integrable (fun x => ∫ y, ‖f y‖ * ‖g (y⁻¹ * x)‖ ∂μ) μ :=
  ((continuous_uncurry_norm_mul_norm a b).integrable_of_hasCompactSupport (μ := μ.prod μ) (hasCompactSupport_uncurry_norm_mul cf cg)).integral_prod_left
theorem l1_eq (a : Continuous f) (b : Continuous g) (cf : HasCompactSupport f) (cg : HasCompactSupport g) :
    ∫ x, ∫ y, ‖f y‖ * ‖g (y⁻¹ * x)‖ ∂μ ∂μ = (∫ y, ‖f y‖ ∂μ) * ∫ y, ‖g y‖ ∂μ := by
  rw [integral_integral_swap_of_hasCompactSupport (continuous_uncurry_norm_mul_norm a b) (hasCompactSupport_uncurry_norm_mul cf cg)]
  simp only [integral_const_mul, integral_mul_left_eq_self (fun x => ‖g x‖), integral_mul_const]
end gen
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} (μ : Measure (GC N)) [μ.IsHaarMeasure]
  {A B : GC N → CochainMatrix N δ}
theorem ent_le (a : Ker w A) (b : Ker w B) (x P Q) :
    ‖kernelConvolution₂ μ A B x P Q‖ ≤ ∑ T, ∫ y, ‖A y P T‖ * ‖B (y⁻¹ * x) T Q‖ ∂μ := by
  have i : ∀ T, Integrable (fun y => ‖A y P T‖ * ‖B (y⁻¹ * x) T Q‖) μ := fun T =>
    ((BumpSmoothing.ker_cont a P T).norm.mul ((BumpSmoothing.ker_cont b T Q).comp (continuous_inv.mul continuous_const)).norm
      ).integrable_of_hasCompactSupport (RingValuedConvolution.ecs a P T).norm.mul_right
  rw [← integral_finsetSum _ fun T _ => i T]
  refine (norm_integral_le_of_norm_le (integrable_finsetSum _ fun T _ => i T) (.of_forall fun y => ?_))
  rw [mul_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun T _ => (norm_mul _ _).le)
theorem l1_ent (a : Ker w A) (b : Ker w B) (P Q) :
    ∫ x, ‖kernelConvolution₂ μ A B x P Q‖ ∂μ ≤ ∑ T, (∫ y, ‖A y P T‖ ∂μ) * ∫ y, ‖B y T Q‖ ∂μ := by
  have i : ∀ T, Integrable (fun x => ∫ y, ‖A y P T‖ * ‖B (y⁻¹ * x) T Q‖ ∂μ) μ := fun T =>
    l1_int μ (BumpSmoothing.ker_cont a P T) (BumpSmoothing.ker_cont b T Q) (RingValuedConvolution.ecs a P T) (RingValuedConvolution.ecs b T Q)
  have e : ∀ T, (∫ y, ‖A y P T‖ ∂μ) * ∫ y, ‖B y T Q‖ ∂μ = ∫ x, ∫ y, ‖A y P T‖ * ‖B (y⁻¹ * x) T Q‖ ∂μ ∂μ := fun T =>
    (l1_eq μ (BumpSmoothing.ker_cont a P T) (BumpSmoothing.ker_cont b T Q) (RingValuedConvolution.ecs a P T) (RingValuedConvolution.ecs b T Q)).symm
  simp only [e]
  rw [← integral_finsetSum _ fun T _ => i T]
  exact integral_mono (BumpSmoothing.ker_int μ (RingValuedConvolution.ker_conv μ a b) P Q).norm (integrable_finsetSum _ fun T _ => i T)
    (ent_le μ a b · P Q)
theorem l1_conv (a : Ker w A) (b : Ker w B) : L1K μ (kernelConvolution₂ μ A B) ≤ L1K μ A * L1K μ B := by
  have nA : ∀ P T, 0 ≤ ∫ y, ‖A y P T‖ ∂μ := fun _ _ => integral_nonneg fun _ => norm_nonneg _
  have h : ∀ P, ∑ Q, ∫ x, ‖kernelConvolution₂ μ A B x P Q‖ ∂μ ≤ (∑ T, ∫ y, ‖A y P T‖ ∂μ) * L1K μ B := fun P => by
    refine (Finset.sum_le_sum fun Q _ => l1_ent μ a b P Q).trans ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (RingValuedConvolution.sum_integral_norm_le_L1K μ T) (nA P T)
  refine (Finset.sum_le_sum fun P _ => h P).trans ?_
  rw [← Finset.sum_mul]
  exact le_rfl
end TwistedTraceFormula.KernelL1Norm
namespace TwistedTraceFormula
open UnitaryBaseChange
theorem l1Conv : ∀ N, L1Conv (N := N) := fun N δ _ _ w μ hμ => by
  have := hμ
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  refine ⟨fun A B a b => KernelL1Norm.l1_conv μ a b, fun S B R R' r s b hR hR' hS hB m => ?_⟩
  have hL : 0 ≤ L1K μ S := RingValuedConvolution.L1K_nonneg μ
  induction m with
  | zero => exact ⟨b, fun _ c => c, by simpa [cpow] using hB, by simp [cpow], by simp [cpow]⟩
  | succ m ih =>
    obtain ⟨k, c, bl, l, cn⟩ := ih
    refine ⟨RingValuedConvolution.ker_conv μ s k, fun a d => RingValuedConvolution.chain_conv μ a (c a d), fun y h => ?_, ?_, ?_⟩
    · have := RingValuedConvolution.conv_ball μ hS bl y h
      convert this using 1
      push_cast; ring
    · refine (KernelL1Norm.l1_conv μ s k).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left l hL
    · refine (RingValuedConvolution.CnK_convK_le μ s k r).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left cn hL
end TwistedTraceFormula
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
structure Pol (cY : GC N → ιP N → ℝ) : Prop where
  cont : Continuous cY
  pol : ∀ y, ∃ κ ∈ (SymmetricComplexGL N).K, y = (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (cY y))) 1 * κ
  eqv : ∀ κ ∈ (SymmetricComplexGL N).K, ∀ y, HermitianOfCoords (cY (κ * y * κ⁻¹)) = κ.val * HermitianOfCoords (cY y) * (κ⁻¹).val
def chi (t : ℝ) : ℂ := ((max 0 (min 1 (3 - 2 * |t|)) : ℝ) : ℂ)
theorem chi_c : Continuous chi := by unfold chi; fun_prop
theorem chi_one {t : ℝ} (h : t ∈ Set.Ioc (0 : ℝ) 1) : chi t = 1 := by
  have : min 1 (3 - 2 * |t|) = 1 := min_eq_left (by rw [abs_of_pos h.1]; linarith [h.2])
  simp [chi, this]
theorem chi_z {t : ℝ} (h : t ∉ Set.Icc (-2 : ℝ) 2) : chi t = 0 := by
  have a : 2 < |t| := by
    by_contra c
    exact h (abs_le.1 (not_lt.1 c))
  have : min 1 (3 - 2 * |t|) ≤ 0 := (min_le_right _ _).trans (by linarith)
  simp [chi, max_eq_left this]
def gz (cY : GC N → ιP N → ℝ) (z : GC N × ℝ) : GC N := (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (cY z.1))) z.2
def mm (φ : GC N → ℂ) (cY : GC N → ιP N → ℝ) (z : GC N × ℝ) : CochainMatrix N δ :=
  (φ z.1 * chi z.2) • (CochainIndexRep w (gz cY z) * ic (cY z.1))
theorem continuous_hermitianOfCoords : Continuous (HermitianOfCoords : (ιP N → ℝ) → M N) := by
  unfold HermitianOfCoords
  exact continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const
theorem continuous_gz {cY : GC N → ιP N → ℝ} (h : Continuous cY) : Continuous (gz cY) := by
  refine (LL N).emb.isInducing.continuous_iff.2 ?_
  have e : (LL N).r ∘ gz cY = fun z => NormedSpace.exp (z.2 • HermitianOfCoords (cY z.1)) := funext fun z => (LL N).r_ex _ _
  rw [e]
  exact NormedSpace.exp_continuous.comp (continuous_snd.smul (continuous_hermitianOfCoords.comp (h.comp continuous_fst)))
theorem continuous_ic : Continuous (ic : (ιP N → ℝ) → CochainMatrix N δ) := by
  unfold ic
  exact continuous_finsetSum _ fun i _ =>
    (Complex.continuous_ofReal.comp (continuous_apply i)).smul continuous_const
variable {φ : GC N → ℂ} {cY : GC N → ιP N → ℝ}
theorem continuous_mm₂ (h : BK φ) (p : Pol cY) : Continuous (mm w φ cY (δ := δ)) := by
  unfold mm
  exact ((h.sm.cont.comp continuous_fst).mul (chi_c.comp continuous_snd)).smul
    (((smooth_EE₂ w).cont.comp (continuous_gz p.cont)).mul (continuous_ic.comp (p.cont.comp continuous_fst)))
theorem hasCompactSupport_mm (h : BK φ) : HasCompactSupport (mm w φ cY (δ := δ)) :=
  HasCompactSupport.intro (h.cs.isCompact.prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))) fun z hz => by
    have : φ z.1 * chi z.2 = 0 := by
      by_cases a : z.1 ∈ tsupport φ
      · have b : z.2 ∉ Set.Icc (-2 : ℝ) 2 := fun b => hz ⟨a, b⟩
        rw [chi_z b, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport a, zero_mul]
    simp [mm, this]
def hK (μ : Measure (GC N)) (φ : GC N → ℂ) (cY : GC N → ιP N → ℝ) (A : GC N → CochainMatrix N δ) : GC N → CochainMatrix N δ :=
  hI (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) (mm w φ cY) (fun z => (gz cY z)⁻¹) A
variable (μ : Measure (GC N)) [μ.IsHaarMeasure]
theorem smooth_hK (hA : IsLocallySmoothRestriction (LL N) A) (h : BK φ) (p : Pol cY) : IsLocallySmoothRestriction (LL N) (hK w μ φ cY A) :=
  smooth_hI hA (continuous_mm₂ w h p) (hasCompactSupport_mm w h) (continuous_gz p.cont).inv
theorem hasCompactSupport_hK (cA : HasCompactSupport A) (h : BK φ) (p : Pol cY) : HasCompactSupport (hK w μ φ cY A) := by
  have c := ((hasCompactSupport_mm w (δ := δ) (cY := cY) h).isCompact.prod cA.isCompact).image
    (f := fun q : (GC N × ℝ) × GC N => gz cY q.1 * q.2) (((continuous_gz p.cont).comp continuous_fst).mul continuous_snd)
  refine HasCompactSupport.intro c fun x hx => ?_
  refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
  by_cases a : z ∈ tsupport (mm w φ cY (δ := δ))
  · have b : (gz cY z)⁻¹ * x * 1 ∉ tsupport A := fun b => hx ⟨(z, _), ⟨a, b⟩, by simp⟩
    have e := image_eq_zero_of_notMem_tsupport b
    show mm w φ cY z * A ((gz cY z)⁻¹ * x * 1) = 0
    rw [e, mul_zero]
  · have e := image_eq_zero_of_notMem_tsupport a
    show mm w φ cY z * A ((gz cY z)⁻¹ * x * 1) = 0
    rw [e, zero_mul]
def D0 (M : CochainMatrix N δ) : Prop := ∀ P Q, M P Q ≠ 0 → Q.1.card = P.1.card
def D1 (M : CochainMatrix N δ) : Prop := ∀ P Q, M P Q ≠ 0 → Q.1.card = P.1.card + 1
theorem degOne_mul_of_degZero_degOne {a b : CochainMatrix N δ} (ha : D0 a) (hb : D1 b) : D1 (a * b) := fun P Q h => by
  obtain ⟨T, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa only [mul_apply] using h)
  rw [hb T Q (right_ne_zero_of_mul e), ha P T (left_ne_zero_of_mul e)]
theorem degOne_mul_of_degOne_degZero {a b : CochainMatrix N δ} (ha : D1 a) (hb : D0 b) : D1 (a * b) := fun P Q h => by
  obtain ⟨T, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa only [mul_apply] using h)
  rw [hb T Q (right_ne_zero_of_mul e), ha P T (left_ne_zero_of_mul e)]
theorem D0_cochainIndexRep (x : GC N) : D0 (CochainIndexRep w x) := fun P Q h => by
  by_contra c
  exact h (by simp [CochainIndexRep, kroneckerMap_apply, Lam_deg (tau x) P.1 Q.1 (Ne.symm c)])
theorem degreeCondition_contraction (j : ιP N) : D1 (io (δ := δ) j) := fun P Q h => by
  have : (eps ℂ j) Q.1 P.1 ≠ 0 := fun e => h (by simp [io, kroneckerMap_apply, e])
  exact eps_deg j _ _ this
theorem degreeCondition_contractionSum (c : ιP N → ℝ) : D1 (ic (δ := δ) c) := fun P Q h => by
  obtain ⟨T, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by simpa only [ic, Matrix.sum_apply] using h)
  have : io (δ := δ) T P Q ≠ 0 := fun e' => e (by simp [e'])
  exact degreeCondition_contraction T P Q this
theorem deg1_hK_of_deg0 (sA : IsLocallySmoothRestriction (LL N) A) (hA : Deg0 A) (h : BK φ) (p : Pol cY) : LowersDegreeByOne (hK w μ φ cY A) := fun x P Q hPQ => by
  by_contra c
  refine hPQ ?_
  have e : hK w μ φ cY A x P Q = ∫ z, (mm w φ cY z * A ((gz cY z)⁻¹ * x * 1)) P Q ∂(μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    ((enC P Q).integral_comp_comm (i_K sA (continuous_mm₂ w h p) (hasCompactSupport_mm w h) (continuous_gz p.cont).inv x)).symm
  rw [e]
  refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
  by_contra d
  have a : D1 (mm w φ cY (δ := δ) z) := fun P Q h => by
    have : (CochainIndexRep w (gz cY z) * ic (δ := δ) (cY z.1)) P Q ≠ 0 := fun e => h (by simp [mm, e])
    exact degOne_mul_of_degZero_degOne (D0_cochainIndexRep w _) (degreeCondition_contractionSum _) P Q this
  exact c (degOne_mul_of_degOne_degZero a (fun P Q h => hA _ P Q h) P Q d)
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
  {φ : GC N → ℂ} {cY : GC N → ιP N → ℝ} (μ : Measure (GC N)) [μ.IsHaarMeasure]
abbrev nu (μ : Measure (GC N)) : Measure (GC N × ℝ) := μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))
theorem Kz_apply_eq_smul_Tg (z : GC N × ℝ) (x : GC N) : IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A z x =
    (φ z.1 * chi z.2) • KernelTranslate₂ w (gz cY z) (fun y => ic (cY z.1) * A y) x := by
  simp only [IntegrandKernel, mm, KernelTranslate₂, smul_mul_assoc, mul_one, Matrix.mul_assoc]
theorem Kz_eq_fun_smul_Tg (z : GC N × ℝ) : IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A z =
    fun x => (φ z.1 * chi z.2) • KernelTranslate₂ w (gz cY z) (fun y => ic (cY z.1) * A y) x := funext (Kz_apply_eq_smul_Tg w z)
theorem DRk_const_smul {B : GC N → CochainMatrix N δ} (hB : IsLocallySmoothRestriction (LL N) B) (c : ℂ) (x : GC N) : DRk w (fun y => c • B y) x = c • DRk w B x := by
  have d : ∀ Z, rightLieDerivative₂ (LL N) Z (fun y => c • B y) x = c • rightLieDerivative₂ (LL N) Z B x := fun Z => ((hB.hR Z x).const_smul c).deriv
  simp only [DRk, d, smul_mul_assoc, smul_add, Finset.smul_sum]
theorem DRk_ic_mul (hA : IsLocallySmoothRestriction (LL N) A) (c : ιP N → ℝ) (u : GC N) : DRk w (fun y => ic c * A y) u = ic c * DRk w A u := by
  simp only [DRk, dR_const_mul hA, Finset.mul_sum, mul_add, Matrix.mul_assoc]
theorem homotopy_integrand_eq (h : Chain w A) (z : GC N × ℝ) (x : GC N) :
    HolomorphicKernelDifferential w (IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A z) x + DRk w (IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A z) x =
    (φ z.1 * chi z.2) • KernelTranslate₂ w (gz cY z) (TotalLeftLieDeriv w (HermitianOfCoords (cY z.1)) A) x := by
  have hA := h.1.s
  have s : IsLocallySmoothRestriction (LL N) (KernelTranslate₂ w (gz cY z) (fun y => ic (cY z.1) * A y)) := smooth_Tg w (hA.cm _) _
  rw [Kz_eq_fun_smul_Tg, Lt_smul w s, DRk_const_smul w s, ← smul_add]
  congr 1
  rw [Lt_T w (hA.cm _), DRk_kernelTranslate w (hA.cm _), ← mul_add, DRk_ic_mul w hA, ← Ll_pointwise_homotopy_identity w h]
  rfl
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
  {ν : Measure Z} [IsLocallyFiniteMeasure ν] {m : Z → CochainMatrix N δ} {g : Z → GC N}
theorem i_Lt (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) (x : GC N) :
    IsIntegrableFunction (fun z => HolomorphicKernelDifferential w (IntegrandKernel m g A z) x) ν :=
  IG_fun_sub (IG_finset_sum _ fun i => IG_const_mul₂ _ (i_Lc w hA hm cm hg _ x)) (IG_const_mul₂ _ (i_K hA hm cm hg x))
theorem IG_DRk_integrandKernel (hA : IsLocallySmoothRestriction (LL N) A) (hm : Continuous m) (cm : HasCompactSupport m) (hg : Continuous g) (x : GC N) :
    IsIntegrableFunction (fun z => DRk w (IntegrandKernel m g A z) x) ν := by
  have d : ∀ (W : (SymmetricComplexGL N).g) z, rightLieDerivative₂ (LL N) W (IntegrandKernel m g A z) x = m z * rightLieDerivative₂ (LL N) W A (g z * x * 1) := fun W z => by
    rw [show IntegrandKernel m g A z = fun y => m z * A (g z * y * 1) from rfl, dR_const_mul (hA.shift (g z) 1), dR_comp_mul_left hA]
  have i2 : ∀ W : (SymmetricComplexGL N).g, IsIntegrableFunction (fun z => rightLieDerivative₂ (LL N) W (IntegrandKernel m g A z) x) ν := fun W => by
    simp only [d]; exact IG_mul_dR_translate hA hm cm hg _ x
  exact IG_finset_sum _ fun i => IG_fun_add (IG_mul_const₂ _ (i2 _)) (IG_mul_const₂ _ (i_K hA hm cm hg x))
theorem conv_int {k B : GC N → CochainMatrix N δ} (sk : IsLocallySmoothRestriction (LL N) k) (sB : IsLocallySmoothRestriction (LL N) B) (ck : HasCompactSupport k) (x : GC N) :
    kernelConvolution₂ μ k B x = ∫ y, k y * B (y⁻¹ * x) ∂μ := by
  have i : IsIntegrableFunction (fun y => k y * B (y⁻¹ * x)) μ :=
    c_int (sk.cont.mul (sB.cont.comp (continuous_inv.mul continuous_const))) ck.mul_right
  ext P Q
  exact (enC P Q).integral_comp_comm i
theorem integral_nu_eq_integral_integral {F : GC N × ℝ → CochainMatrix N δ} (h : IsIntegrableFunction F (nu μ)) :
    ∫ z, F z ∂(nu μ) = ∫ y, (∫ t in Set.Ioc (0 : ℝ) 1, F (y, t)) ∂μ := integral_prod F h
theorem dK_one_hK_eq_integral (h : Chain w A) (hφ : BK φ) (p : Pol cY)
    (hl : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, hK w μ φ cY A (g * x) = kA w g * hK w μ φ cY A x) (x : GC N) :
    dK w 1 (hK w μ φ cY A) x = ∫ z, (φ z.1 * chi z.2) • KernelTranslate₂ w (gz cY z) (TotalLeftLieDeriv w (HermitianOfCoords (cY z.1)) A) x ∂(nu μ) := by
  have hA := h.1.s
  have sh := smooth_hK w μ hA hφ p
  have hm := continuous_mm₂ (δ := δ) w hφ p
  have cm := hasCompactSupport_mm (δ := δ) (cY := cY) w hφ
  have hg : Continuous fun z => (gz cY z)⁻¹ := (continuous_gz p.cont).inv
  have a1 := i_Lt (ν := nu μ) w hA hm cm hg x
  have a2 := IG_DRk_integrandKernel (ν := nu μ) w hA hm cm hg x
  rw [dK1 sh, ← Lt_eq w sh hl]
  simp only [← homotopy_integrand_eq w h]
  rw [integral_add_of_IG a1 a2]
  exact congrArg₂ (· + ·) (Lt_int w hA hm cm hg x) (DRk_hI_eq_integral w hA hm cm hg x)
theorem i_F (h : Chain w A) (hφ : BK φ) (p : Pol cY) (x : GC N) :
    IsIntegrableFunction (fun z : GC N × ℝ => (φ z.1 * chi z.2) • KernelTranslate₂ w (gz cY z) (TotalLeftLieDeriv w (HermitianOfCoords (cY z.1)) A) x) (nu μ) := by
  have hA := h.1.s
  have hm := continuous_mm₂ (δ := δ) w hφ p
  have cm := hasCompactSupport_mm (δ := δ) (cY := cY) w hφ
  have hg : Continuous fun z => (gz cY z)⁻¹ := (continuous_gz p.cont).inv
  simp only [← homotopy_integrand_eq w h]
  exact IG_fun_add (i_Lt (ν := nu μ) w hA hm cm hg x) (IG_DRk_integrandKernel (ν := nu μ) w hA hm cm hg x)
theorem e_in (h : Chain w A) (p : Pol cY) (y x : GC N) :
    ∫ t in Set.Ioc (0 : ℝ) 1, (φ y * chi t) • KernelTranslate₂ w (gz cY (y, t)) (TotalLeftLieDeriv w (HermitianOfCoords (cY y)) A) x =
      φ y • (CochainIndexRep w y * A (y⁻¹ * x) - A x) := by
  have hA := h.1.s
  obtain ⟨κ, hκ, ey⟩ := p.pol y
  have e3 : ∫ t in Set.Ioc (0 : ℝ) 1, (φ y * chi t) • KernelTranslate₂ w (gz cY (y, t)) (TotalLeftLieDeriv w (HermitianOfCoords (cY y)) A) x =
      ∫ t in Set.Ioc (0 : ℝ) 1, φ y • KernelTranslate₂ w (gz cY (y, t)) (TotalLeftLieDeriv w (HermitianOfCoords (cY y)) A) x :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [chi_one ht, mul_one]
  rw [e3, integral_const_smul_cochainMatrix, ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  have := kernelTranslate_sub_eq_integral w hA (HermitianOfCoords (cY y)) x
  have e5 : KernelTranslate₂ w ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords (cY y))) 1) A x = CochainIndexRep w y * A (y⁻¹ * x) := by
    rw [← T_pol w h.1.eqL hκ, ← ey]
  rw [← e5]
  exact this.symm
theorem conv_sub (hφ : BK φ) (hA : IsLocallySmoothRestriction (LL N) A) (m1 : ∫ x, φ x ∂μ = 1) (x : GC N) :
    ∫ y, (pE w φ y * A (y⁻¹ * x) - φ y • A x) ∂μ = kernelConvolution₂ μ (pE w φ) A x - A x := by
  have sk : IsLocallySmoothRestriction (LL N) (pE w φ) := (ker_pE (w := w) hφ).s
  have ck : HasCompactSupport (pE w φ) := (ker_pE (w := w) hφ).cs
  have i1 : IsIntegrableFunction (fun y => pE w φ y * A (y⁻¹ * x)) μ :=
    c_int (sk.cont.mul (hA.cont.comp (continuous_inv.mul continuous_const))) ck.mul_right
  have i2 : IsIntegrableFunction (fun y => φ y • A x) μ := c_int (hφ.sm.cont.smul continuous_const) hφ.cs.smul_right
  have e7 : ∫ y, φ y • A x ∂μ = A x := by
    ext P Q
    have a := (enC P Q).integral_comp_comm i2
    have b : ∫ y, enC P Q (φ y • A x) ∂μ = ∫ y, φ y * A x P Q ∂μ := rfl
    have c : ∫ y, φ y * A x P Q ∂μ = A x P Q := by rw [integral_mul_const, m1, one_mul]
    exact a.symm.trans (b.trans c)
  rw [integral_sub_of_IG i1 i2, e7, conv_int μ sk hA ck x]
theorem convK_pE_sub_eq_dK_hK (h : Chain w A) (hφ : BK φ) (p : Pol cY) (m1 : ∫ x, φ x ∂μ = 1)
    (hl : ∀ g ∈ (SymmetricComplexGL N).K, ∀ x, hK w μ φ cY A (g * x) = kA w g * hK w μ φ cY A x) (x : GC N) :
    kernelConvolution₂ μ (pE w φ) A x - A x = dK w 1 (hK w μ φ cY A) x := by
  have e4 : ∀ y, φ y • (CochainIndexRep w y * A (y⁻¹ * x) - A x) = pE w φ y * A (y⁻¹ * x) - φ y • A x := fun y => by
    rw [smul_sub, pE, smul_mul_assoc]
  refine Eq.symm ((dK_one_hK_eq_integral w μ h hφ p hl x).trans ((integral_nu_eq_integral_integral μ (i_F w μ h hφ p x)).trans (Eq.trans ?_ (conv_sub w μ hφ h.1.s m1 x))))
  exact integral_congr_ae (.of_forall fun y => (e_in w h p y x).trans (e4 y))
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
  {φ : GC N → ℂ} {cY : GC N → ιP N → ℝ} (μ : Measure (GC N)) [μ.IsHaarMeasure]
theorem cochainIndexRep_mul_io (x : GC N) (i : ιP N) : CochainIndexRep w x * io i = ∑ j, tau x j i • (io j * CochainIndexRep w x) := by
  simp only [CochainIndexRep, io, ← mul_kronecker_mul, one_mul, mul_one, Lam_iota _ (tau_To x), Finset.sum_mul]
  rw [finset_sum_kronecker]; simp only [smul_mul_assoc, smul_kronecker]
theorem c_conj {x : GC N} {c c' : ιP N → ℝ} (h : HermitianOfCoords c' = x.val * HermitianOfCoords c * (x⁻¹).val) (j : ιP N) :
    (c' j : ℂ) = ∑ i, tau x j i * c i := by
  have a : (HermitianBasisMatrix₂ j * HermitianOfCoords c').trace = c' j := by
    simp [HermitianOfCoords, Finset.mul_sum, trace_sum, trace_smul, trace_Yv_mul_Yv]
  have b := tr_sum j (fun k => (c k : ℂ)) x.val (x⁻¹).val
  rw [← a, h]
  simp only [HermitianOfCoords] at b ⊢
  rw [b]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
theorem ic_mul_EE_of_conj {x : GC N} {c c' : ιP N → ℝ} (h : HermitianOfCoords c' = x.val * HermitianOfCoords c * (x⁻¹).val) :
    ic c' * CochainIndexRep w x = CochainIndexRep w x * ic c := by
  simp only [ic, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, cochainIndexRep_mul_io, Finset.smul_sum, smul_smul, c_conj h, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
theorem pt_eq (h : Chain w A) (hφ : BK φ) (p : Pol cY) {κ : GC N} (hκ : κ ∈ (SymmetricComplexGL N).K) (y : GC N) (t : ℝ) (x : GC N) :
    mm w φ cY (κ * y * κ⁻¹, t) * A ((gz cY (κ * y * κ⁻¹, t))⁻¹ * (κ * x) * 1) =
      kA w κ * (mm w φ cY (y, t) * A ((gz cY (y, t))⁻¹ * x * 1)) := by
  have ey := p.eqv κ hκ y
  have hx : (κ⁻¹).val * κ.val = 1 := by rw [← Units.val_mul]; simp
  set g := gz cY (y, t) with hg
  set g' := gz cY (κ * y * κ⁻¹, t) with hg'
  have e1 : g' * κ = κ * g := by
    have a := ex_mul_eq_mul_ex_cj κ (HermitianOfCoords (cY (κ * y * κ⁻¹))) t
    have b : cj κ (HermitianOfCoords (cY (κ * y * κ⁻¹))) = HermitianOfCoords (cY y) := by
      rw [ey, cj]
      calc _ = ((κ⁻¹).val * κ.val) * HermitianOfCoords (cY y) * ((κ⁻¹).val * κ.val) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hx]; simp
    rw [b] at a
    exact a
  have e2 : g'⁻¹ * (κ * x) * 1 = κ * (g⁻¹ * x * 1) := by
    have : g' = κ * g * κ⁻¹ := by rw [← e1]; group
    rw [this]; group
  have e3 : φ (κ * y * κ⁻¹) = φ y := by rw [hφ.kr _ (inv_mem hκ), hφ.kl _ hκ]
  rw [e2, h.1.eqL _ hκ, ← cochainIndexRep_eq_kA w hκ]
  simp only [mm, e3, smul_mul_assoc, mul_smul_comm]
  congr 1
  have e4 := ic_mul_EE_of_conj w ey
  simp only [← hg, ← hg']
  calc CochainIndexRep w g' * ic (cY (κ * y * κ⁻¹)) * (CochainIndexRep w κ * A (g⁻¹ * x * 1))
      = CochainIndexRep w g' * (ic (cY (κ * y * κ⁻¹)) * CochainIndexRep w κ) * A (g⁻¹ * x * 1) := by simp only [Matrix.mul_assoc]
    _ = CochainIndexRep w (g' * κ) * ic (cY y) * A (g⁻¹ * x * 1) := by rw [e4, cochainIndexRep_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [e1, cochainIndexRep_mul]; simp only [Matrix.mul_assoc]
theorem hK_mul_left_equivariant (h : Chain w A) (hφ : BK φ) (p : Pol cY) {κ : GC N} (hκ : κ ∈ (SymmetricComplexGL N).K) (x : GC N) :
    hK w μ φ cY A (κ * x) = kA w κ * hK w μ φ cY A x := by
  have : μ.IsMulRightInvariant := BumpSmoothing.gc_right μ
  have hm := continuous_mm₂ (δ := δ) w hφ p
  have cm := hasCompactSupport_mm (δ := δ) (cY := cY) w hφ
  have hg : Continuous fun z => (gz cY z)⁻¹ := (continuous_gz p.cont).inv
  have i1 := i_K (ν := nu μ) h.1.s hm cm hg (κ * x)
  have i2 := i_K (ν := nu μ) h.1.s hm cm hg x
  have e : ∀ y : GC N, ∫ t in Set.Ioc (0 : ℝ) 1, IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A (κ * y * κ⁻¹, t) (κ * x) =
      kA w κ * ∫ t in Set.Ioc (0 : ℝ) 1, IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A (y, t) x := fun y => by
    have c : Continuous fun t : ℝ => IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A (y, t) x :=
      (hm.comp (Continuous.prodMk_right y)).mul (c_A h.1.s (hg.comp (Continuous.prodMk_right y)) x)
    have i : IsIntegrableFunction (fun t : ℝ => IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A (y, t) x) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      c.integrableOn_Ioc
    rw [← integral_const_mul_of_IG _ i]
    exact integral_congr_ae (.of_forall fun t => pt_eq w h hφ p hκ y t x)
  have i3 : IsIntegrableFunction (fun y => ∫ t in Set.Ioc (0 : ℝ) 1, IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A (y, t) x) μ := Integrable.integral_prod_left i2
  set H : GC N → CochainMatrix N δ := fun y => ∫ t in Set.Ioc (0 : ℝ) 1, IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A (y, t) (κ * x) with hH
  have e1 : hK w μ φ cY A (κ * x) = ∫ y, H y ∂μ := integral_nu_eq_integral_integral μ i1
  have e2 : hK w μ φ cY A x = ∫ y, (∫ t in Set.Ioc (0 : ℝ) 1, IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A (y, t) x) ∂μ := integral_nu_eq_integral_integral μ i2
  have e3 : ∫ y, H (κ * y * κ⁻¹) ∂μ = ∫ y, H y ∂μ := by
    have a := integral_mul_left_eq_self (μ := μ) (fun y => H (y * κ⁻¹)) κ
    have b := integral_mul_right_eq_self (μ := μ) H κ⁻¹
    exact a.trans b
  rw [e1, e2, ← e3, ← integral_const_mul_of_IG _ i3]
  exact integral_congr_ae (.of_forall e)
theorem hK_mul_right_equivariant (h : Chain w A) (hφ : BK φ) (p : Pol cY) {κ : GC N} (hκ : κ ∈ (SymmetricComplexGL N).K) (x : GC N) :
    hK w μ φ cY A (x * κ) = hK w μ φ cY A x * kA w κ := by
  have hm := continuous_mm₂ (δ := δ) w hφ p
  have cm := hasCompactSupport_mm (δ := δ) (cY := cY) w hφ
  have hg : Continuous fun z => (gz cY z)⁻¹ := (continuous_gz p.cont).inv
  have i2 := i_K (ν := nu μ) h.1.s hm cm hg x
  have e : hK w μ φ cY A x * kA w κ = ∫ z, IntegrandKernel (mm w φ cY) (fun z => (gz cY z)⁻¹) A z x * kA w κ ∂(nu μ) := (integral_mul_const_of_IG _ i2).symm
  rw [e]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show mm w φ cY z * A ((gz cY z)⁻¹ * (x * κ) * 1) = mm w φ cY z * A ((gz cY z)⁻¹ * x * 1) * kA w κ
  have : (gz cY z)⁻¹ * (x * κ) * 1 = ((gz cY z)⁻¹ * x * 1) * κ := by group
  rw [this, h.1.eqR _ hκ, Matrix.mul_assoc]
theorem ker_hK (h : Chain w A) (hφ : BK φ) (p : Pol cY) : Ker w (hK w μ φ cY A) :=
  ⟨smK (smooth_hK w μ h.1.s hφ p), hasCompactSupport_hK w μ h.1.cs hφ p, fun _ hg x => hK_mul_left_equivariant w μ h hφ p hg x, fun _ hg x => hK_mul_right_equivariant w μ h hφ p hg x⟩
theorem hom_phi (h : Chain w A) (hφ : BK φ) (p : Pol cY) (m1 : ∫ x, φ x ∂μ = 1) :
    Ker w (hK w μ φ cY A) ∧ LowersDegreeByOne (hK w μ φ cY A) ∧ ∀ x, kernelConvolution₂ μ (pE w φ) A x - A x = dK w 1 (hK w μ φ cY A) x :=
  ⟨ker_hK w μ h hφ p, deg1_hK_of_deg0 w μ h.1.s h.2.1 hφ p, convK_pE_sub_eq_dK_hK w μ h hφ p m1 fun _ hg x => hK_mul_left_equivariant w μ h hφ p hg x⟩
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {π : UnitaryContinuousRep (GC N)}
def ac (M : CochainMatrix N δ) (g : GC N) (c : CH π δ) : CH π δ := (WithLp.equiv 2 _).symm fun p => ∑ q, M p q • π.ρ g (c q)
theorem ac_ap (M : CochainMatrix N δ) (g : GC N) (c : CH π δ) (p) : ac M g c p = ∑ q, M p q • π.ρ g (c q) := rfl
def fr (M : CochainMatrix N δ) : ℝ := ∑ p, ∑ q, ‖M p q‖
theorem fr_nn (M : CochainMatrix N δ) : 0 ≤ fr M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem ac_sub (M M' : CochainMatrix N δ) (g : GC N) (c : CH π δ) : ac (M - M') g c = ac M g c - ac M' g c := by
  ext p; simp [ac_ap, sub_smul, Finset.sum_sub_distrib]
theorem ac_add (M M' : CochainMatrix N δ) (g : GC N) (c : CH π δ) : ac (M + M') g c = ac M g c + ac M' g c := by
  ext p; simp [ac_ap, add_smul, Finset.sum_add_distrib]
theorem ac_smul (z : ℂ) (M : CochainMatrix N δ) (g : GC N) (c : CH π δ) : ac (z • M) g c = z • ac M g c := by
  ext p; simp [ac_ap, Finset.smul_sum, mul_smul]
theorem ac_one_ap (g : GC N) (c : CH π δ) (p) : ac 1 g c p = π.ρ g (c p) := by
  simp [ac_ap, one_apply, ite_smul]
theorem ac_one (g : GC N) (c : CH π δ) : ‖ac 1 g c‖ = ‖c‖ := by
  have a : ‖ac 1 g c‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun p _ => by rw [ac_one_ap, LinearIsometryEquiv.norm_map]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 a
theorem ac_le (M : CochainMatrix N δ) (g : GC N) (c : CH π δ) : ‖ac M g c‖ ≤ fr M * ‖c‖ := by
  have e : ∀ p, ‖ac M g c p‖ ≤ (∑ q, ‖M p q‖) * ‖c‖ := fun p => by
    rw [ac_ap, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_smul, LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le c q) (norm_nonneg _)
  have s : ∀ v : CH π δ, ‖v‖ ≤ ∑ p, ‖v p‖ := fun v => by
    have : ‖v‖ ^ 2 ≤ (∑ p, ‖v p‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    exact (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).1 this
  refine (s _).trans ((Finset.sum_le_sum fun p _ => e p).trans ?_)
  rw [fr, Finset.sum_mul]
theorem ac_mul (M M' : CochainMatrix N δ) (g g' : GC N) (c : CH π δ) : ac M g (ac M' g' c) = ac (M * M') (g * g') c := by
  ext p
  simp only [ac_ap, map_sum, map_smul, Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  simp [LinearIsometryEquiv.coe_mul]
theorem ac_K {κ : GC N} (hκ : κ ∈ (SymmetricComplexGL N).K) {c : CH π δ} (hc : c ∈ CoK w π) : ac (kA w κ) κ c = c := by
  ext p; exact hc κ hκ p
theorem ac_cont {k : GC N → CochainMatrix N δ} (hk : Continuous k) (c : CH π δ) : Continuous fun x => ac (k x) x c := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => continuous_finsetSum _ fun q _ => ?_)
  exact ((enC p q).continuous.comp hk).smul (π.cont (c q))
theorem i_ac (μ : Measure (GC N)) [μ.IsHaarMeasure] {k : GC N → CochainMatrix N δ} (hk : Continuous k) (cs : HasCompactSupport k) (c : CH π δ) :
    Integrable (fun x => ac (k x) x c) μ :=
  (ac_cont hk c).integrable_of_hasCompactSupport (HasCompactSupport.intro cs.isCompact fun x hx => by
    have : k x = 0 := image_eq_zero_of_notMem_tsupport hx
    ext p; simp [ac_ap, this])
theorem opF_eq_integral_of_continuous (μ : Measure (GC N)) [μ.IsHaarMeasure] {k : GC N → CochainMatrix N δ} (hk : Continuous k) (cs : HasCompactSupport k) (c : CH π δ) :
    opF μ π k c = ∫ x, ac (k x) x c ∂μ := by
  ext p
  exact ((PiLp.proj 2 (𝕜 := ℂ) (fun _ : CochainIndex N δ => π.E) p).integral_comp_comm (i_ac μ hk cs c))
theorem opF_eq_integral_of_ker (μ : Measure (GC N)) [μ.IsHaarMeasure] {k : GC N → CochainMatrix N δ} (hk : Ker w k) (c : CH π δ) :
    opF μ π k c = ∫ x, ac (k x) x c ∂μ := opF_eq_integral_of_continuous μ hk.s.cont hk.cs c
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology MeasureTheory LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem fr_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : CochainMatrix N δ, fr M ≤ C * ‖M‖ := by
  refine ⟨Fintype.card (CochainIndex N δ), by positivity, fun M => ?_⟩
  have r : ∀ p, ∑ q, ‖M p q‖ ≤ ‖M‖ := fun p => by
    have a : ∑ q, ‖M p q‖₊ ≤ ‖M‖₊ := by
      rw [Matrix.linfty_opNNNorm_def]
      exact Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊) (Finset.mem_univ p)
    have b := NNReal.coe_le_coe.2 a
    simpa only [NNReal.coe_sum, coe_nnnorm] using b
  refine (Finset.sum_le_sum fun p _ => r p).trans ?_
  simp
theorem c_ray : Continuous fun z : (ιP N → ℝ) × ℝ => (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords z.1)) z.2 := by
  refine (LL N).emb.isInducing.continuous_iff.2 ?_
  have e : (LL N).r ∘ (fun z : (ιP N → ℝ) × ℝ => (SymmetricComplexGL N).ex (mkZ (HermitianOfCoords z.1)) z.2) = fun z => NormedSpace.exp (z.2 • HermitianOfCoords z.1) :=
    funext fun z => (LL N).r_ex _ _
  rw [e]
  exact NormedSpace.exp_continuous.comp (continuous_snd.smul (continuous_hermitianOfCoords.comp continuous_fst))
theorem exists_norm_cochainIndexRep_ex_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ιP N → ℝ, ‖c‖ ≤ 1 → ∀ t ∈ Set.Icc (-2 : ℝ) 2, ‖CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords c)) t)‖ ≤ C := by
  have k : IsCompact (Metric.closedBall (0 : ιP N → ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC⟩ := (k.image ((smooth_EE₂ w).cont.comp c_ray).norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun c hc t ht => ((hC ⟨(c, t), ⟨by simpa using hc, ht⟩, rfl⟩).trans (le_max_left _ _))⟩
theorem exists_norm_Ym_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ιP N → ℝ, ‖HermitianOfCoords c‖ ≤ C * ‖c‖ := by
  refine ⟨∑ i, ‖HermitianBasisMatrix₂ (n := N) i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun c => ?_⟩
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c i) (norm_nonneg _)
theorem exists_norm_ic_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ιP N → ℝ, ‖ic (δ := δ) c‖ ≤ C * ‖c‖ := by
  refine ⟨∑ i, ‖io (δ := δ) (N := N) i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun c => ?_⟩
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Complex.norm_real, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c i) (norm_nonneg _)
theorem exists_norm_dE_Ym_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ιP N → ℝ, ‖dE w (mkZ (HermitianOfCoords c))‖ ≤ C * ‖c‖ := by
  obtain ⟨T₀, -, -, h0⟩ := (smooth_EE₂ w).exT 1
  obtain ⟨C, c0, hC⟩ := exists_norm_Ym_le (N := N)
  refine ⟨‖T₀‖ * C, mul_nonneg (norm_nonneg _) c0, fun c => ?_⟩
  have a : dE w (mkZ (HermitianOfCoords c)) = T₀ (HermitianOfCoords c) := by rw [dE_eq_dR_EE_one, h0]; simp
  rw [a, mul_assoc]
  exact (T₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC c) (norm_nonneg _))
theorem lipschitz_exists_fr_EE_ex_sub_one_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ιP N → ℝ, ‖c‖ ≤ 1 → fr (CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ (HermitianOfCoords c)) 1) - 1) ≤ C * ‖c‖ := by
  obtain ⟨C₁, a1, h1⟩ := exists_norm_cochainIndexRep_ex_le w
  obtain ⟨C₂, a2, h2⟩ := exists_norm_dE_Ym_le w
  obtain ⟨C₃, a3, h3⟩ := fr_le (N := N) (δ := δ)
  refine ⟨C₃ * (C₁ * C₂), by positivity, fun c hc => ?_⟩
  set Z := HermitianOfCoords c
  have f := kernelTranslate_sub_eq_integral w (smooth_const_lieGroup (1 : CochainMatrix N δ)) Z 1
  have e1 : KernelTranslate₂ w ((SymmetricComplexGL N).ex (mkZ Z) 1) (fun _ => (1 : CochainMatrix N δ)) 1 = CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ Z) 1) := by simp [KernelTranslate₂]
  have e2 : ∀ t, KernelTranslate₂ w ((SymmetricComplexGL N).ex (mkZ Z) t) (TotalLeftLieDeriv w Z fun _ => (1 : CochainMatrix N δ)) 1 = CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ Z) t) * dE w (mkZ Z) := fun t => by
    have : ∀ u, dL (LL N) (mkZ Z) (fun _ => (1 : CochainMatrix N δ)) u = 0 := fun u => by simp [dL]
    simp [KernelTranslate₂, TotalLeftLieDeriv, this]
  rw [e1] at f
  simp only [e2] at f
  rw [f]
  refine (h3 _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ a3
  have b : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖CochainIndexRep w ((SymmetricComplexGL N).ex (mkZ Z) t) * dE w (mkZ Z)‖ ≤ C₁ * (C₂ * ‖c‖) := fun t ht => by
    have ht' : t ∈ Set.Icc (-2 : ℝ) 2 := by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (norm_mul_le _ _).trans (mul_le_mul (h1 c hc t ht') (h2 c) (norm_nonneg _) a1)
  have := intervalIntegral.norm_integral_le_of_norm_le_const b
  simp only [sub_zero, abs_one, mul_one] at this
  rw [mul_assoc]; exact this
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open MeasureTheory Matrix Filter Topology LocalHarmonicAnalysis
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
def kernelLaplacian (w : (SymmetricComplexGL N).CoefficientSystem δ) (k : GC N → CochainMatrix N δ) (x : GC N) : CochainMatrix N δ := (w.cas : ℂ) • k x -
  (∑ i, dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) k) x - ∑ a, dL (LL N) ((SymmetricComplexGL N).X a) (dL (LL N) ((SymmetricComplexGL N).X a) k) x)
def KugaLemmaForKernels (N : ℕ) : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ),
  (∀ h, Ker w h → LowersDegreeByOne h → Chain w (dK w 1 h)) ∧
  (∀ C, Chain w C → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, dK w 1 h x = kernelLaplacian w C x) ∧
  ∀ (μ : Measure (GC N)), μ.IsHaarMeasure → ∀ (π : UnitaryContinuousRep (GC N)) (k : GC N → CochainMatrix N δ), Ker w k → ∀ c : CH π δ,
    SmC π (opF μ π k c) ∧ Lap w π (opF μ π k c) = opF μ π (kernelLaplacian w k) c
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
def LaplacianBumpL1Bound (N : ℕ) : Prop := ∀ (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)), μ.IsHaarMeasure → ∀ C : ℝ, 0 ≤ C → ∃ C₄ : ℝ, 0 < C₄ ∧
  ∀ (s : ℝ) (φ : GC N → ℝ), 0 < s → s ≤ 1 → BK (fun x => (φ x : ℂ)) → (∀ x, 0 ≤ φ x) → ∫ x, φ x ∂μ = 1 → (∀ x, φ x ≠ 0 → qf x ≤ s ^ 2) →
    (∀ i, ∫ x, |dL (LL N) ((SymmetricComplexGL N).Y i) φ x| ∂μ ≤ C / s) → (∀ i, ∫ x, |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x| ∂μ ≤ C / s ^ 2) →
    L1K μ (kernelLaplacian w (pE w fun x => (φ x : ℂ))) ≤ C₄ / s ^ 2
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution UnitaryTraceFormula.MatrixFrobeniusNorm
variable {N : ℕ}
def wv (x : GC N) : M N := ((x⁻¹).val)ᴴ
def CompanionMatrixDifference (x : GC N) : M N := x.val - wv x
theorem inv_val (x : GC N) : (x⁻¹).val * x.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
theorem val_inv (x : GC N) : x.val * (x⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
theorem conjTranspose_wv_mul_val (x : GC N) : (wv x)ᴴ * x.val = 1 := by rw [wv, conjTranspose_conjTranspose, inv_val]
theorem wv_mul_conjTranspose_val (x : GC N) : wv x * x.valᴴ = 1 := by rw [wv, ← conjTranspose_mul, val_inv, conjTranspose_one]
theorem conjTranspose_val_mul_wv (x : GC N) : x.valᴴ * wv x = 1 := by rw [wv, ← conjTranspose_mul, inv_val, conjTranspose_one]
theorem qf_eq_fn_sq_add_fn_sq_sub (x : GC N) : qf x = fn x.val ^ 2 + fn (wv x) ^ 2 - 2 * N := by
  rw [fn_sq, fn_sq, ip, ip, qf, wv, conjTranspose_conjTranspose, Matrix.trace_mul_comm x.val,
    Matrix.trace_mul_comm ((x⁻¹).val)ᴴ]
theorem qf_eq_fn_sq (x : GC N) : qf x = fn (CompanionMatrixDifference x) ^ 2 := by
  have h1 : (x.valᴴ * wv x).trace.re = N := by rw [conjTranspose_val_mul_wv]; simp
  have h2 : ((wv x)ᴴ * x.val).trace.re = N := by rw [conjTranspose_wv_mul_val]; simp
  rw [qf_eq_fn_sq_add_fn_sq_sub, fn_sq, fn_sq, fn_sq, ip, ip, ip, CompanionMatrixDifference, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, h1, h2]
  ring
theorem qf_nonneg₂ (x : GC N) : 0 ≤ qf x := by rw [qf_eq_fn_sq]; positivity
theorem fn_val_sq_le_qf_add (x : GC N) : fn x.val ^ 2 ≤ qf x + 2 * N := by rw [qf_eq_fn_sq_add_fn_sq_sub]; nlinarith [sq_nonneg (fn (wv x))]
theorem fn_wv_sq_le_qf_add (x : GC N) : fn (wv x) ^ 2 ≤ qf x + 2 * N := by rw [qf_eq_fn_sq_add_fn_sq_sub]; nlinarith [sq_nonneg (fn x.val)]
theorem qf_one_eq_zero : qf (1 : GC N) = 0 := by simp [qf]; ring
theorem auxGroupFunction_inv (x : GC N) : qf x⁻¹ = qf x := by
  simp only [qf, inv_inv]
  rw [Matrix.trace_mul_comm (x⁻¹).val, Matrix.trace_mul_comm x.valᴴ]
  ring
theorem qf_unitary_mul (k x : GC N) (hk : k.valᴴ * k.val = 1) : qf (k * x) = qf x := by
  have e : (k⁻¹).val = k.valᴴ := by
    have := congrArg (· * (k⁻¹).val) hk
    simpa [Matrix.mul_assoc, val_inv] using this.symm
  have h2 : k.val * k.valᴴ = 1 := by rw [← e, val_inv]
  have a : ((k * x).val * (k * x).valᴴ).trace = (x.val * x.valᴴ).trace := by
    rw [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hk, Matrix.mul_one]
  have b : (((k * x)⁻¹).valᴴ * ((k * x)⁻¹).val).trace = ((x⁻¹).valᴴ * (x⁻¹).val).trace := by
    rw [_root_.mul_inv_rev, Units.val_mul, e, conjTranspose_mul, conjTranspose_conjTranspose,
      show k.val * (x⁻¹).valᴴ * ((x⁻¹).val * k.valᴴ) = k.val * ((x⁻¹).valᴴ * (x⁻¹).val) * k.valᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hk, Matrix.one_mul]
  simp only [qf, a, b]
theorem qf_mul_left_of_mem_K {k : GC N} (hk : k ∈ (SymmetricComplexGL N).K) (x : GC N) : qf (k * x) = qf x := by
  have h : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) := hk
  clear hk
  induction h using Subgroup.closure_induction generalizing x with
  | mem g hg => exact qf_unitary_mul g x hg
  | one => simp
  | mul a b _ _ ha hb => rw [mul_assoc, ha, hb]
  | inv a _ ha => rw [← ha (a⁻¹ * x), mul_inv_cancel_left]
theorem qf_mul_right_of_mem_K {k : GC N} (hk : k ∈ (SymmetricComplexGL N).K) (x : GC N) : qf (x * k) = qf x := by
  rw [← auxGroupFunction_inv, _root_.mul_inv_rev, qf_mul_left_of_mem_K (inv_mem hk), auxGroupFunction_inv]
end TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
end
end
section
open Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution UnitaryTraceFormula.MatrixFrobeniusNorm
variable {N : ℕ}
def ctC : M N →L[ℝ] M N := LinearMap.toContinuousLinearMap
  { toFun := conjTranspose, map_add' := conjTranspose_add, map_smul' := fun c X => by simp [conjTranspose_smul] }
def trC : M N →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun X => X.trace.re, map_add' := fun X Y => by simp [trace_add], map_smul' := fun c X => by simp [trace_smul] }
theorem ctC_apply (X : M N) : ctC X = Xᴴ := rfl
theorem trC_apply (X : M N) : trC X = X.trace.re := rfl
def Tm (C X : M N) : ℝ := (C * (X * Xᴴ)).trace.re
def TraceFormAtValue (C : M N) (x : GC N) : ℝ := Tm C x.val
def TraceFormAtCompanion (C : M N) (x : GC N) : ℝ := Tm C (wv x)
theorem smooth_Tf (C : M N) : IsLocallySmoothRestriction (LL N) (TraceFormAtValue C) :=
  (smooth_r₂ (L := LL N)).comp (f := fun X : M N => trC (C * (X * ctC X)))
    (trC.contDiff.comp (contDiff_const.mul (contDiff_id.mul ctC.contDiff)))
theorem smooth_Uf (C : M N) : IsLocallySmoothRestriction (LL N) (TraceFormAtCompanion C) :=
  ((smooth_r₂ (L := LL N)).inv).comp (f := fun X : M N => trC (C * (ctC X * ctC (ctC X))))
    (trC.contDiff.comp (contDiff_const.mul (ctC.contDiff.mul (ctC.contDiff.comp ctC.contDiff))))
theorem qf_eq_Tf_add_Uf_sub : (qf : GC N → ℝ) = fun x => TraceFormAtValue 1 x + TraceFormAtCompanion 1 x - 2 * N := by
  funext x; simp [qf, TraceFormAtValue, TraceFormAtCompanion, Tm, wv]
theorem smooth_qf : IsLocallySmoothRestriction (LL N) (qf : GC N → ℝ) := by
  rw [qf_eq_Tf_add_Uf_sub]; exact ((smooth_Tf 1).add (smooth_Uf 1)).sub (smooth_const_lieGroup _)
theorem continuous_qf₂ : Continuous (qf : GC N → ℝ) := smooth_qf.cont
theorem hdm {a : ℝ → M N} {a' : M N} (h : HasDerivAt a a' 0) (C : M N) :
    HasDerivAt (fun t => Tm C (a t)) ((C * (a' * (a 0)ᴴ + a 0 * a'ᴴ)).trace.re) 0 :=
  trC.hasFDerivAt.comp_hasDerivAt 0 ((h.mul (ctC.hasFDerivAt.comp_hasDerivAt 0 h)).const_mul C)
theorem tr_alg (C Y X : M N) : (C * (Y * X * Xᴴ + X * (Xᴴ * Y))).trace.re = ((C * Y + Y * C) * (X * Xᴴ)).trace.re := by
  have h : (C * (X * (Xᴴ * Y))).trace = (Y * C * (X * Xᴴ)).trace := by
    rw [show C * (X * (Xᴴ * Y)) = (C * (X * Xᴴ)) * Y by simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_add, Matrix.add_mul, trace_add, trace_add, h]
  simp only [Matrix.mul_assoc]
theorem hasDerivAt_traceFormAtValue {Y : M N} (hY : Yᴴ = Y) (C : M N) (x : GC N) :
    HasDerivAt (fun t => TraceFormAtValue C ((SymmetricComplexGL N).ex (mkZ Y) t * x)) (TraceFormAtValue (C * Y + Y * C) x) 0 := by
  have a : HasDerivAt (fun t => ((SymmetricComplexGL N).ex (mkZ Y) t * x).val) (Y * x.val) 0 := cL (L := LL N) (mkZ Y) x
  have e0 : (SymmetricComplexGL N).ex (mkZ Y) 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero _
  refine (hdm a C).congr_deriv ?_
  simp only [e0, one_mul, conjTranspose_mul, hY, TraceFormAtValue, Tm]
  exact tr_alg C Y x.val
theorem hasDerivAt_traceFormAtCompanion {Y : M N} (hY : Yᴴ = Y) (C : M N) (x : GC N) :
    HasDerivAt (fun t => TraceFormAtCompanion C ((SymmetricComplexGL N).ex (mkZ Y) t * x)) (-TraceFormAtCompanion (C * Y + Y * C) x) 0 := by
  have b : HasDerivAt (fun t => (((SymmetricComplexGL N).ex (mkZ Y) t * x)⁻¹).val) ((x⁻¹).val * -Y) 0 := by
    have := (hasDerivAt_ex_inv_val_zero (mkZ Y)).const_mul (x⁻¹).val
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    show (((SymmetricComplexGL N).ex (mkZ Y) t * x)⁻¹).val = (x⁻¹).val * (((SymmetricComplexGL N).ex (mkZ Y) t)⁻¹).val
    rw [_root_.mul_inv_rev, Units.val_mul]
  have hn : (-Y)ᴴ = -Y := by rw [conjTranspose_neg, hY]
  have a0 : HasDerivAt (fun t => wv ((SymmetricComplexGL N).ex (mkZ Y) t * x)) (ctC ((x⁻¹).val * -Y)) 0 := ctC.hasFDerivAt.comp_hasDerivAt 0 b
  have a : HasDerivAt (fun t => wv ((SymmetricComplexGL N).ex (mkZ Y) t * x)) (-Y * wv x) 0 := by
    refine a0.congr_deriv ?_
    rw [ctC_apply, conjTranspose_mul, hn, wv]
  have e0 : (SymmetricComplexGL N).ex (mkZ Y) 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero _
  refine (hdm a C).congr_deriv ?_
  simp only [e0, one_mul, conjTranspose_mul, hn, TraceFormAtCompanion, Tm]
  rw [tr_alg C (-Y) (wv x)]
  rw [show C * -Y + -Y * C = -(C * Y + Y * C) by rw [Matrix.mul_neg, Matrix.neg_mul]; abel, Matrix.neg_mul, trace_neg, Complex.neg_re]
def aq (Y : M N) (x : GC N) : ℝ := TraceFormAtValue (Y + Y) x - TraceFormAtCompanion (Y + Y) x
theorem smooth_aq (Y : M N) : IsLocallySmoothRestriction (LL N) (aq Y) := (smooth_Tf _).sub (smooth_Uf _)
theorem dL_qf_eq_aq {Y : M N} (hY : Yᴴ = Y) (x : GC N) : dL (LL N) (mkZ Y) qf x = aq Y x := by
  have h := ((hasDerivAt_traceFormAtValue hY 1 x).add (hasDerivAt_traceFormAtCompanion hY 1 x)).sub_const (2 * (N : ℝ))
  have : dL (LL N) (mkZ Y) qf x = TraceFormAtValue (1 * Y + Y * 1) x + -TraceFormAtCompanion (1 * Y + Y * 1) x := by
    rw [qf_eq_Tf_add_Uf_sub]; exact h.deriv
  rw [this, aq]; simp only [Matrix.one_mul, Matrix.mul_one]; ring
def qfSecondLeftDeriv (Y : M N) (x : GC N) : ℝ := TraceFormAtValue ((Y + Y) * Y + Y * (Y + Y)) x + TraceFormAtCompanion ((Y + Y) * Y + Y * (Y + Y)) x
theorem dL_aq_eq_qfSecondLeftDeriv {Y : M N} (hY : Yᴴ = Y) (x : GC N) : dL (LL N) (mkZ Y) (aq Y) x = qfSecondLeftDeriv Y x := by
  have h := (hasDerivAt_traceFormAtValue hY (Y + Y) x).sub (hasDerivAt_traceFormAtCompanion hY (Y + Y) x)
  have : dL (LL N) (mkZ Y) (aq Y) x = TraceFormAtValue ((Y + Y) * Y + Y * (Y + Y)) x - -TraceFormAtCompanion ((Y + Y) * Y + Y * (Y + Y)) x := h.deriv
  rw [this, qfSecondLeftDeriv]; ring
theorem tr_le (C X : M N) : |(C * X).trace.re| ≤ fn C * fn X := by
  have := abs_ip_le_fn_mul_fn Cᴴ X
  rwa [ip, conjTranspose_conjTranspose, fn_conjTranspose] at this
theorem traceFormAtValue_eq (C : M N) (x : GC N) : TraceFormAtValue C x = (C * (x.val * x.valᴴ)).trace.re := rfl
theorem Uf_eq_trace_re (C : M N) (x : GC N) : TraceFormAtCompanion C x = (C * (wv x * (wv x)ᴴ)).trace.re := rfl
theorem abs_qfSecondLeftDeriv_le (Y : M N) (x : GC N) : |qfSecondLeftDeriv Y x| ≤ 4 * (fn Y * fn Y) * (fn x.val ^ 2 + fn (wv x) ^ 2) := by
  have hC : fn ((Y + Y) * Y + Y * (Y + Y)) ≤ 4 * (fn Y * fn Y) := by
    have h1 : fn (Y + Y) ≤ 2 * fn Y := by linarith [fn_add Y Y]
    have h2 := fn_mul (Y + Y) Y
    have h3 := fn_mul Y (Y + Y)
    have h4 := fn_add ((Y + Y) * Y) (Y * (Y + Y))
    nlinarith [fn_nn Y]
  have h1 : fn (x.val * x.valᴴ) ≤ fn x.val ^ 2 := by have := fn_mul x.val x.valᴴ; rw [fn_conjTranspose] at this; nlinarith
  have h2 : fn (wv x * (wv x)ᴴ) ≤ fn (wv x) ^ 2 := by have := fn_mul (wv x) (wv x)ᴴ; rw [fn_conjTranspose] at this; nlinarith
  rw [qfSecondLeftDeriv, traceFormAtValue_eq, Uf_eq_trace_re]
  have a := tr_le ((Y + Y) * Y + Y * (Y + Y)) (x.val * x.valᴴ)
  have b := tr_le ((Y + Y) * Y + Y * (Y + Y)) (wv x * (wv x)ᴴ)
  have c := abs_add_le (((Y + Y) * Y + Y * (Y + Y)) * (x.val * x.valᴴ)).trace.re (((Y + Y) * Y + Y * (Y + Y)) * (wv x * (wv x)ᴴ)).trace.re
  have n0 := fn_nn ((Y + Y) * Y + Y * (Y + Y))
  have n1 := fn_nn (x.val * x.valᴴ)
  have n2 := fn_nn (wv x * (wv x)ᴴ)
  calc _ ≤ _ := c
    _ ≤ _ := add_le_add a b
    _ = fn ((Y + Y) * Y + Y * (Y + Y)) * (fn (x.val * x.valᴴ) + fn (wv x * (wv x)ᴴ)) := by ring
    _ ≤ _ := mul_le_mul hC (add_le_add h1 h2) (by positivity) (by have := fn_nn Y; positivity)
theorem abs_aq_le_fn_mul (Y : M N) (x : GC N) : |aq Y x| ≤ 2 * fn Y * (fn (CompanionMatrixDifference x) * (fn x.val + fn (wv x))) := by
  have e : aq Y x = ((Y + Y) * (CompanionMatrixDifference x * x.valᴴ + wv x * (CompanionMatrixDifference x)ᴴ)).trace.re := by
    have : CompanionMatrixDifference x * x.valᴴ + wv x * (CompanionMatrixDifference x)ᴴ = x.val * x.valᴴ - wv x * (wv x)ᴴ := by
      simp only [CompanionMatrixDifference, Matrix.sub_mul, conjTranspose_sub, Matrix.mul_sub, wv_mul_conjTranspose_val]; abel
    rw [aq, this, traceFormAtValue_eq, Uf_eq_trace_re, Matrix.mul_sub, trace_sub, Complex.sub_re]
  have h1 : fn (Y + Y) ≤ 2 * fn Y := by linarith [fn_add Y Y]
  have h2 : fn (CompanionMatrixDifference x * x.valᴴ + wv x * (CompanionMatrixDifference x)ᴴ) ≤ fn (CompanionMatrixDifference x) * (fn x.val + fn (wv x)) := by
    have a := fn_mul (CompanionMatrixDifference x) x.valᴴ
    have b := fn_mul (wv x) (CompanionMatrixDifference x)ᴴ
    rw [fn_conjTranspose] at a b
    have c := fn_add (CompanionMatrixDifference x * x.valᴴ) (wv x * (CompanionMatrixDifference x)ᴴ)
    nlinarith
  rw [e]
  exact (tr_le _ _).trans (mul_le_mul h1 h2 (fn_nn _) (by have := fn_nn Y; positivity))
theorem isCompact_frobenius_ball (R : ℝ) : IsCompact {X : M N | fn X ≤ R} := by
  have c : Continuous (toM (n := N)) := LinearMap.continuous_of_finiteDimensional toM.toLinearMap
  have := (isCompact_closedBall (0 : E N) R).image c
  convert this using 1
  ext X
  constructor
  · intro h; exact ⟨toM.symm X, by simpa [fn] using h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; simpa [fn] using hy
theorem isCompact_qf_le (c : ℝ) : IsCompact {x : GC N | qf x ≤ c} := by
  have hQ := isCompact_frobenius_ball (N := N) (c + 2 * N + 1)
  have hC := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hQ.prod (hQ.image MulOpposite.continuous_op))
  refine hC.of_isClosed_subset (isClosed_le continuous_qf₂ continuous_const) fun x hx => ?_
  have bd : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ c + 2 * N → a ≤ c + 2 * N + 1 := fun a h0 h => by nlinarith [sq_nonneg (a - 1)]
  have hx' : qf x ≤ c := hx
  have h1 : fn x.val ≤ c + 2 * N + 1 := bd _ (fn_nn _) (by linarith [fn_val_sq_le_qf_add x])
  have h2 : fn (wv x) ≤ c + 2 * N + 1 := bd _ (fn_nn _) (by linarith [fn_wv_sq_le_qf_add x])
  refine ⟨h1, (x⁻¹).val, ?_, rfl⟩
  show fn (x⁻¹).val ≤ _
  rw [← fn_conjTranspose]; exact h2
end TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution UnitaryTraceFormula.MatrixFrobeniusNorm
variable {N : ℕ}
theorem step {B ε s : ℝ} (hB : 1 ≤ B) (hs : 0 < s) (hsB : s * B ^ 3 ≤ 1 / 2) (hε : 8 * B * ε ≤ 1) (hε0 : 0 ≤ ε)
    {y g : GC N} {Z : M N} (hZ : Zᴴ = Z) (hZB : fn Z ≤ B) (hg : g.val = 1 + (s / 2) • Z)
    (hy : fn (wv y) ≤ B) (hA : fn ((1 / s) • (y.val * y.valᴴ - 1) - Z) ≤ ε) : qf (g⁻¹ * y) ≤ (s / 2) ^ 2 := by
  have hGh : g.valᴴ = g.val := by rw [hg]; simp [conjTranspose_add, conjTranspose_smul, hZ]
  have e1 : g.val * (g⁻¹ * y).val = y.val := by rw [Units.val_mul, ← Matrix.mul_assoc, val_inv, Matrix.one_mul]
  have e2 : wv (g⁻¹ * y) = g.val * wv y := by
    rw [wv, _root_.mul_inv_rev, inv_inv, Units.val_mul, conjTranspose_mul, hGh]; rfl
  have e3 : g.val * CompanionMatrixDifference (g⁻¹ * y) = (y.val * y.valᴴ - g.val * g.val) * wv y := by
    rw [CompanionMatrixDifference, Matrix.mul_sub, e1, e2, Matrix.sub_mul, Matrix.mul_assoc y.val, conjTranspose_val_mul_wv, Matrix.mul_one, Matrix.mul_assoc]
  have hB3 : B ≤ B ^ 3 := by nlinarith [sq_nonneg B, mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 hB)]
  have hsB1 : s * B ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hB3 hs.le).trans hsB
  have hz : fn ((s / 2) • Z) ≤ 1 / 2 := by
    rw [fn_smul, abs_of_pos (by positivity)]
    nlinarith [fn_nn Z]
  have b := one_add_bd hz (show (1 + (s / 2) • Z) * CompanionMatrixDifference (g⁻¹ * y) = (y.val * y.valᴴ - g.val * g.val) * wv y by rw [← hg]; exact e3)
  have hs0 : s ≠ 0 := hs.ne'
  have e4 : y.val * y.valᴴ - g.val * g.val = s • ((1 / s) • (y.val * y.valᴴ - 1) - Z) - (s ^ 2 / 4) • (Z * Z) := by
    have h1 : g.val * g.val = 1 + s • Z + (s ^ 2 / 4) • (Z * Z) := by
      rw [hg]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      module
    rw [h1, smul_sub, smul_smul, mul_one_div_cancel hs0, one_smul]
    abel
  have h1 : fn (y.val * y.valᴴ - g.val * g.val) ≤ s * ε + s ^ 2 / 4 * B ^ 2 := by
    rw [e4]
    refine (fn_sub _ _).trans (add_le_add ?_ ?_)
    · rw [fn_smul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left hA hs.le
    · rw [fn_smul, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (fn_mul Z Z).trans (by nlinarith [fn_nn Z])
  have h2 : fn ((y.val * y.valᴴ - g.val * g.val) * wv y) ≤ (s * ε + s ^ 2 / 4 * B ^ 2) * B :=
    (fn_mul _ _).trans (mul_le_mul h1 hy (fn_nn _) (by positivity))
  have h3 : fn (CompanionMatrixDifference (g⁻¹ * y)) ≤ s / 2 := by
    refine b.trans ?_
    have a1 : s * (8 * B * ε) ≤ s := by nlinarith
    have a2 : s * (s * B ^ 3) ≤ s * (1 / 2) := mul_le_mul_of_nonneg_left hsB hs.le
    nlinarith
  rw [qf_eq_fn_sq]
  exact pow_le_pow_left₀ (fn_nn _) h3 2
theorem cover (N : ℕ) : ∃ (t : Finset (M N)) (s₁ : ℝ), 0 < s₁ ∧ s₁ ≤ 1 ∧ ∀ s, 0 < s → s ≤ s₁ → ∃ g : M N → GC N,
    ∀ y, qf y ≤ s ^ 2 → ∃ Z ∈ t, qf ((g Z)⁻¹ * y) ≤ (s / 2) ^ 2 := by
  set B : ℝ := 2 * N + 1 with hBd
  have hB : 1 ≤ B := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hB0 : 0 < B := by linarith
  have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB
  obtain ⟨t, ht, hcov⟩ := net (n := N) B (1 / (8 * B)) (by positivity)
  refine ⟨t, 1 / (2 * B ^ 3), by positivity, ?_, fun s hs hs1 => ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  have hsB : s * B ^ 3 ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hs1
    linarith
  have hs1' : s ≤ 1 := by nlinarith
  have hsB1 : s * B ≤ 1 / 2 := by
    have : B ≤ B ^ 3 := by nlinarith [sq_nonneg B, mul_nonneg (sub_nonneg.2 hB) (sub_nonneg.2 hB)]
    exact (mul_le_mul_of_nonneg_left this hs.le).trans hsB
  have ex : ∀ Z : M N, ∃ g : GC N, Z ∈ t → g.val = 1 + (s / 2) • Z := fun Z => by
    by_cases hZ : Z ∈ t
    · have hz : fn ((s / 2) • Z) ≤ 1 / 2 := by
        rw [fn_smul, abs_of_pos (by positivity)]
        nlinarith [fn_nn Z, (ht Z hZ).2]
      exact ⟨(one_add_unit hz).unit, fun _ => rfl⟩
    · exact ⟨1, fun h => absurd h hZ⟩
  choose g hg using ex
  refine ⟨g, fun y hy => ?_⟩
  have hq : qf y ≤ 1 := by nlinarith
  have hD : fn (CompanionMatrixDifference y) ≤ s := (sq_le_sq₀ (fn_nn _) hs.le).1 (qf_eq_fn_sq y ▸ hy)
  have bd : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ B → a ≤ B := fun a h0 h => by nlinarith
  have hx : fn y.val ≤ B := bd _ (fn_nn _) (by linarith [fn_val_sq_le_qf_add y])
  have hw : fn (wv y) ≤ B := bd _ (fn_nn _) (by linarith [fn_wv_sq_le_qf_add y])
  have eP : y.val * y.valᴴ - 1 = CompanionMatrixDifference y * y.valᴴ := by rw [CompanionMatrixDifference, Matrix.sub_mul, wv_mul_conjTranspose_val]
  have hAh : ((1 / s) • (y.val * y.valᴴ - 1))ᴴ = (1 / s) • (y.val * y.valᴴ - 1) := by
    simp [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul]
  have hAB : fn ((1 / s) • (y.val * y.valᴴ - 1)) ≤ B := by
    rw [fn_smul, abs_of_pos (by positivity), eP]
    have h := fn_mul (CompanionMatrixDifference y) y.valᴴ
    rw [fn_conjTranspose] at h
    have h2 : fn (CompanionMatrixDifference y * y.valᴴ) ≤ s * B := h.trans (mul_le_mul hD hx (fn_nn _) hs.le)
    rw [one_div, inv_mul_le_iff₀ hs]
    exact h2
  obtain ⟨Z, hZ, hZ2⟩ := hcov _ hAh hAB
  refine ⟨Z, hZ, step hB hs hsB ?_ (by positivity) (ht Z hZ).1 (ht Z hZ).2 (hg Z hZ) hw hZ2.le⟩
  rw [mul_one_div_cancel (by positivity)]
theorem dbl (μ : Measure (GC N)) [μ.IsHaarMeasure] {s : ℝ} {t : Finset (M N)} {g : M N → GC N}
    (h : ∀ y, qf y ≤ s ^ 2 → ∃ Z ∈ t, qf ((g Z)⁻¹ * y) ≤ (s / 2) ^ 2) :
    μ.real {x : GC N | qf x ≤ s ^ 2} ≤ t.card * μ.real {x : GC N | qf x ≤ (s / 2) ^ 2} := by
  have hsub : {x : GC N | qf x ≤ s ^ 2} ⊆ ⋃ Z ∈ t, (fun y => (g Z)⁻¹ * y) ⁻¹' {x : GC N | qf x ≤ (s / 2) ^ 2} := fun y hy => by
    obtain ⟨Z, hZ, e⟩ := h y hy
    exact Set.mem_biUnion hZ e
  have h1 : μ {x : GC N | qf x ≤ s ^ 2} ≤ t.card * μ {x : GC N | qf x ≤ (s / 2) ^ 2} := by
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [measure_preimage_mul]
    simp
  have hf : μ {x : GC N | qf x ≤ (s / 2) ^ 2} ≠ ⊤ := (isCompact_qf_le _).measure_lt_top.ne
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf) h1
  simpa [Measure.real, ENNReal.toReal_mul] using this
end TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution UnitaryTraceFormula.MatrixFrobeniusNorm
variable {N : ℕ}
def fb (u : ℝ) : ℝ := Real.smoothTransition ((1 - u) * (4 / 3))
theorem contDiff_fb : ContDiff ℝ ∞ fb :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)
theorem fb_nonneg₂ (u : ℝ) : 0 ≤ fb u := Real.smoothTransition.nonneg _
theorem fb_eq_one_of_le {u : ℝ} (h : u ≤ 1 / 4) : fb u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem fb_eq_zero_of_one_le {u : ℝ} (h : 1 ≤ u) : fb u = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith)
def d1 : ℝ → ℝ := deriv fb
def d2 : ℝ → ℝ := deriv d1
theorem contDiff_d1 : ContDiff ℝ ∞ d1 := (contDiff_infty_iff_deriv.1 contDiff_fb).2
theorem contDiff_d2 : ContDiff ℝ ∞ d2 := (contDiff_infty_iff_deriv.1 contDiff_d1).2
theorem hd0 (v : ℝ) : HasDerivAt fb (d1 v) v := ((contDiff_infty_iff_deriv.1 contDiff_fb).1 v).hasDerivAt
theorem hd1 (v : ℝ) : HasDerivAt d1 (d2 v) v := ((contDiff_infty_iff_deriv.1 contDiff_d1).1 v).hasDerivAt
theorem d1_zero {u : ℝ} (h : 1 < u) : d1 u = 0 := by
  have : fb =ᶠ[𝓝 u] fun _ => 0 := by filter_upwards [lt_mem_nhds h] with v hv using fb_eq_zero_of_one_le hv.le
  rw [d1, this.deriv_eq]; simp
theorem d2_zero {u : ℝ} (h : 1 < u) : d2 u = 0 := by
  have : d1 =ᶠ[𝓝 u] fun _ => 0 := by filter_upwards [lt_mem_nhds h] with v hv using d1_zero hv
  rw [d2, this.deriv_eq]; simp
theorem d_bd : ∃ c : ℝ, 0 < c ∧ ∀ u, 0 ≤ u → u ≤ 1 → |d1 u| ≤ c ∧ |d2 u| ≤ c := by
  obtain ⟨c1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) contDiff_d1.continuous.continuousOn
  obtain ⟨c2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) contDiff_d2.continuous.continuousOn
  refine ⟨|c1| + |c2| + 1, by positivity, fun u a b => ⟨?_, ?_⟩⟩
  · have := h1 u ⟨a, b⟩
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self c1, abs_nonneg c2]
  · have := h2 u ⟨a, b⟩
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self c2, abs_nonneg c1]
theorem hL0 {ψ : GC N → ℝ} (hψ : IsLocallySmoothRestriction (LL N) ψ) (Z : (SymmetricComplexGL N).g) (x : GC N) :
    HasDerivAt (fun t => ψ ((SymmetricComplexGL N).ex Z t * x)) (dL (LL N) Z ψ x) 0 := hψ.hL Z x
theorem ev0 (Z : (SymmetricComplexGL N).g) (x : GC N) : (SymmetricComplexGL N).ex Z 0 * x = x := by
  have e0 : (SymmetricComplexGL N).ex Z 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero _
  rw [e0, one_mul]
theorem hL_comp {ψ : GC N → ℝ} (hψ : IsLocallySmoothRestriction (LL N) ψ) {F F1 : ℝ → ℝ} (h : ∀ v, HasDerivAt F (F1 v) v) (Z : (SymmetricComplexGL N).g) (x : GC N) :
    HasDerivAt (fun t => F (ψ ((SymmetricComplexGL N).ex Z t * x))) (F1 (ψ x) * dL (LL N) Z ψ x) 0 := by
  have a : HasDerivAt F (F1 (ψ x)) (ψ ((SymmetricComplexGL N).ex Z 0 * x)) := by rw [ev0]; exact h _
  exact a.comp 0 (hL0 hψ Z x)
theorem int_bd (μ : Measure (GC N)) [μ.IsHaarMeasure] {h : GC N → ℝ} {S : Set (GC N)} (hc : IsCompact S) (hm : MeasurableSet S) {K : ℝ}
    (ho : ∀ x, x ∉ S → h x = 0) (hi : ∀ x ∈ S, |h x| ≤ K) : ∫ x, |h x| ∂μ ≤ K * μ.real S := by
  have e : ∫ x in S, |h x| ∂μ = ∫ x, |h x| ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [ho x hx]
  rw [← e]
  have := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun x => |h x|) (s := S) (C := K) hc.measure_lt_top
    (fun x hx => by simpa using hi x hx)
  exact (le_abs_self _).trans (by simpa using this)
end TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution UnitaryTraceFormula.MatrixFrobeniusNorm
variable {N : ℕ}
theorem sc {g g' : ℝ → ℝ} (h : ∀ v, HasDerivAt g (g' v) v) (a r v : ℝ) :
    HasDerivAt (fun v => a * g (r * v)) ((fun v => a * r * g' (r * v)) v) v := by
  have h1 : HasDerivAt (fun v : ℝ => r * v) r v := by simpa using (hasDerivAt_id v).const_mul r
  have h2 : HasDerivAt g (g' (r * v)) ((fun v : ℝ => r * v) v) := h _
  refine ((h2.comp v h1).const_mul a).congr_deriv ?_
  ring
theorem leftDeriv_scaled_bump {Y : M N} (hY : Yᴴ = Y) (a r : ℝ) (x : GC N) :
    dL (LL N) (mkZ Y) (fun y => a * fb (r * qf y)) x = a * r * d1 (r * qf x) * aq Y x := by
  have h := (hL_comp smooth_qf (sc hd0 a r) (mkZ Y) x).deriv
  rw [dL_qf_eq_aq hY] at h
  exact h
theorem lieDeriv_lieDeriv_bump_quadForm {Y : M N} (hY : Yᴴ = Y) (a r : ℝ) (x : GC N) :
    dL (LL N) (mkZ Y) (dL (LL N) (mkZ Y) (fun y => a * fb (r * qf y))) x =
      a * r * r * d2 (r * qf x) * aq Y x * aq Y x + a * r * d1 (r * qf x) * qfSecondLeftDeriv Y x := by
  have e : dL (LL N) (mkZ Y) (fun y => a * fb (r * qf y)) = fun x => a * r * d1 (r * qf x) * aq Y x :=
    funext (leftDeriv_scaled_bump hY a r)
  rw [e]
  have A := hL_comp smooth_qf (sc hd1 (a * r) r) (mkZ Y) x
  have Bd := hL0 (smooth_aq Y) (mkZ Y) x
  have h := (A.mul Bd).deriv
  rw [dL_qf_eq_aq hY, dL_aq_eq_qfSecondLeftDeriv hY] at h
  simp only [ev0] at h
  exact h
theorem fnY (i : ιP N) : fn (HermitianBasisMatrix₂ i) = 1 := by
  have : fn (HermitianBasisMatrix₂ i) ^ 2 = 1 ^ 2 := by rw [fn_sq, ip_Yv_Yv_orthonormal]; simp
  exact (sq_eq_sq₀ (fn_nn _) zero_le_one).1 this
theorem sq_bd {a B : ℝ} (h0 : 0 ≤ a) (hB : 1 ≤ B) (h : a ^ 2 ≤ B) : a ≤ B := by nlinarith
theorem abs_aq_Yv_le_of_qf_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (i : ιP N) {x : GC N} (hx : qf x ≤ s ^ 2) :
    |aq (HermitianBasisMatrix₂ i) x| ≤ 4 * (2 * N + 1) * s := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hq : qf x ≤ 1 := by nlinarith
  have hD : fn (CompanionMatrixDifference x) ≤ s := (sq_le_sq₀ (fn_nn _) hs.le).1 (qf_eq_fn_sq x ▸ hx)
  have h1 : fn x.val ≤ 2 * N + 1 := sq_bd (fn_nn _) (by linarith) (by linarith [fn_val_sq_le_qf_add x])
  have h2 : fn (wv x) ≤ 2 * N + 1 := sq_bd (fn_nn _) (by linarith) (by linarith [fn_wv_sq_le_qf_add x])
  have := abs_aq_le_fn_mul (HermitianBasisMatrix₂ i) x
  rw [fnY] at this
  have h3 : fn (CompanionMatrixDifference x) * (fn x.val + fn (wv x)) ≤ s * (2 * (2 * N + 1)) :=
    mul_le_mul hD (by linarith) (add_nonneg (fn_nn _) (fn_nn _)) hs.le
  linarith
theorem abs_qfSecondLeftDeriv_Yv_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (i : ιP N) {x : GC N} (hx : qf x ≤ s ^ 2) :
    |qfSecondLeftDeriv (HermitianBasisMatrix₂ i) x| ≤ 4 * (2 * N + 1) := by
  have hq : qf x ≤ 1 := by nlinarith
  have := abs_qfSecondLeftDeriv_le (HermitianBasisMatrix₂ i) x
  rw [fnY] at this
  have e := qf_eq_fn_sq_add_fn_sq_sub x
  linarith
theorem u_mem {s : ℝ} (hs : 0 < s) {x : GC N} (hx : qf x ≤ s ^ 2) : 0 ≤ (s ^ 2)⁻¹ * qf x ∧ (s ^ 2)⁻¹ * qf x ≤ 1 := by
  have h2 : 0 < s ^ 2 := by positivity
  exact ⟨mul_nonneg (inv_pos.2 h2).le (qf_nonneg₂ x), by rwa [inv_mul_le_iff₀ h2, mul_one]⟩
theorem u_gt {s : ℝ} (hs : 0 < s) {x : GC N} (hx : s ^ 2 < qf x) : 1 < (s ^ 2)⁻¹ * qf x := by
  have h2 : 0 < s ^ 2 := by positivity
  rwa [lt_inv_mul_iff₀ h2, mul_one]
theorem bd1 {a c s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hs1 : s ≤ 1) (c0 : 0 ≤ c)
    (hc : ∀ u, 0 ≤ u → u ≤ 1 → |d1 u| ≤ c ∧ |d2 u| ≤ c) (i : ιP N) {x : GC N} (hx : qf x ≤ s ^ 2) :
    |a * (s ^ 2)⁻¹ * d1 ((s ^ 2)⁻¹ * qf x) * aq (HermitianBasisMatrix₂ i) x| ≤ a * (4 * (2 * N + 1) * c / s) := by
  obtain ⟨u0, u1⟩ := u_mem hs hx
  have h1 := (hc _ u0 u1).1
  have h2 := abs_aq_Yv_le_of_qf_le hs hs1 i hx
  have hr : 0 ≤ a * (s ^ 2)⁻¹ := by positivity
  calc _ = a * (s ^ 2)⁻¹ * |d1 ((s ^ 2)⁻¹ * qf x)| * |aq (HermitianBasisMatrix₂ i) x| := by rw [abs_mul, abs_mul, abs_of_nonneg hr]
    _ ≤ a * (s ^ 2)⁻¹ * c * (4 * (2 * N + 1) * s) := by gcongr
    _ = _ := by field_simp
theorem bd2 {a c s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hs1 : s ≤ 1) (c0 : 0 ≤ c)
    (hc : ∀ u, 0 ≤ u → u ≤ 1 → |d1 u| ≤ c ∧ |d2 u| ≤ c) (i : ιP N) {x : GC N} (hx : qf x ≤ s ^ 2) :
    |a * (s ^ 2)⁻¹ * (s ^ 2)⁻¹ * d2 ((s ^ 2)⁻¹ * qf x) * aq (HermitianBasisMatrix₂ i) x * aq (HermitianBasisMatrix₂ i) x + a * (s ^ 2)⁻¹ * d1 ((s ^ 2)⁻¹ * qf x) * qfSecondLeftDeriv (HermitianBasisMatrix₂ i) x| ≤
      a * ((16 * (2 * N + 1) ^ 2 + 4 * (2 * N + 1)) * c / s ^ 2) := by
  obtain ⟨u0, u1⟩ := u_mem hs hx
  obtain ⟨h1, h1'⟩ := hc _ u0 u1
  have h2 := abs_aq_Yv_le_of_qf_le hs hs1 i hx
  have h3 := abs_qfSecondLeftDeriv_Yv_le hs hs1 i hx
  have hr : 0 ≤ a * (s ^ 2)⁻¹ := by positivity
  have hr2 : 0 ≤ a * (s ^ 2)⁻¹ * (s ^ 2)⁻¹ := by positivity
  have A : |a * (s ^ 2)⁻¹ * (s ^ 2)⁻¹ * d2 ((s ^ 2)⁻¹ * qf x) * aq (HermitianBasisMatrix₂ i) x * aq (HermitianBasisMatrix₂ i) x| ≤
      a * (s ^ 2)⁻¹ * (s ^ 2)⁻¹ * c * (4 * (2 * N + 1) * s) * (4 * (2 * N + 1) * s) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr2]
    gcongr
  have Bd : |a * (s ^ 2)⁻¹ * d1 ((s ^ 2)⁻¹ * qf x) * qfSecondLeftDeriv (HermitianBasisMatrix₂ i) x| ≤ a * (s ^ 2)⁻¹ * c * (4 * (2 * N + 1)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr]
    gcongr
  refine (abs_add_le _ _).trans ((add_le_add A Bd).trans (le_of_eq ?_))
  field_simp
  ring
end TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution UnitaryTraceFormula.MatrixFrobeniusNorm TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
theorem existsBumpAtSmallScale_holds (N : ℕ) : ExistsBumpAtSmallScale N := by
  intro μ hμ
  have := hμ
  obtain ⟨t, s₁, p1, p2, hcov⟩ := cover N
  obtain ⟨c, c0, hc⟩ := d_bd
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB : (0 : ℝ) < 2 * N + 1 := by linarith
  refine ⟨(16 * (2 * N + 1) ^ 2 + 4 * (2 * N + 1)) * c * (t.card + 1), s₁, by positivity, p1, fun s hs hs1 => ?_⟩
  obtain ⟨g, hg⟩ := hcov s hs hs1
  have hD := dbl μ hg
  have hsle : s ≤ 1 := hs1.trans p2
  have h2 : 0 < s ^ 2 := by positivity
  have cont : Continuous fun x : GC N => fb ((s ^ 2)⁻¹ * qf x) := contDiff_fb.continuous.comp (continuous_const.mul continuous_qf₂)
  have out : ∀ x : GC N, s ^ 2 < qf x → fb ((s ^ 2)⁻¹ * qf x) = 0 := fun x hx => fb_eq_zero_of_one_le (u_gt hs hx).le
  have cs : HasCompactSupport fun x : GC N => fb ((s ^ 2)⁻¹ * qf x) :=
    HasCompactSupport.intro (isCompact_qf_le (s ^ 2)) fun x hx => out x (not_le.1 hx)
  have int := cont.integrable_of_hasCompactSupport (μ := μ) cs
  have mS : MeasurableSet {x : GC N | qf x ≤ s ^ 2} := (isClosed_le continuous_qf₂ continuous_const).measurableSet
  have mS' : MeasurableSet {x : GC N | qf x ≤ (s / 2) ^ 2} := (isClosed_le continuous_qf₂ continuous_const).measurableSet
  have v0 : 0 < μ.real {x : GC N | qf x ≤ (s / 2) ^ 2} := by
    have ho : IsOpen {x : GC N | qf x < (s / 2) ^ 2} := isOpen_lt continuous_qf₂ continuous_const
    have hp := ho.measure_pos μ ⟨1, by show qf (1 : GC N) < _; rw [qf_one_eq_zero]; positivity⟩
    have h3 := hp.trans_le (measure_mono (t := {x : GC N | qf x ≤ (s / 2) ^ 2}) fun x hx => show qf x ≤ (s / 2) ^ 2 from (show qf x < (s / 2) ^ 2 from hx).le)
    exact ENNReal.toReal_pos h3.ne' (isCompact_qf_le _).measure_lt_top.ne
  have vm : μ.real {x : GC N | qf x ≤ (s / 2) ^ 2} ≤ ∫ x, fb ((s ^ 2)⁻¹ * qf x) ∂μ := by
    calc μ.real {x : GC N | qf x ≤ (s / 2) ^ 2} = ∫ x in {x : GC N | qf x ≤ (s / 2) ^ 2}, (1 : ℝ) ∂μ := by simp
      _ = ∫ x in {x : GC N | qf x ≤ (s / 2) ^ 2}, fb ((s ^ 2)⁻¹ * qf x) ∂μ := setIntegral_congr_fun mS' fun x hx => by
          refine (fb_eq_one_of_le ?_).symm
          have hx' : qf x ≤ (s / 2) ^ 2 := hx
          rw [inv_mul_le_iff₀ h2]
          nlinarith
      _ ≤ _ := setIntegral_le_integral int (.of_forall fun x => fb_nonneg₂ _)
  have m0 : 0 < ∫ x, fb ((s ^ 2)⁻¹ * qf x) ∂μ := v0.trans_le vm
  set m := ∫ x, fb ((s ^ 2)⁻¹ * qf x) ∂μ with hm
  have a0 : 0 ≤ m⁻¹ := (inv_pos.2 m0).le
  have aS : m⁻¹ * μ.real {x : GC N | qf x ≤ s ^ 2} ≤ t.card := by
    rw [inv_mul_le_iff₀ m0]
    refine hD.trans ?_
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left vm (Nat.cast_nonneg _)
  have T0 : (0 : ℝ) ≤ t.card := Nat.cast_nonneg _
  refine ⟨fun x => m⁻¹ * fb ((s ^ 2)⁻¹ * qf x), ⟨?_, ?_, fun k hk x => ?_, fun k hk x => ?_⟩, fun x => mul_nonneg a0 (fb_nonneg₂ _), ?_, fun x => ?_,
    fun x hx => ?_, fun i => ?_, fun i => ?_⟩
  · exact smooth_qf.comp (f := fun v => ((m⁻¹ * fb ((s ^ 2)⁻¹ * v) : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_fb.comp (contDiff_const.mul contDiff_id))))
  · exact HasCompactSupport.intro (isCompact_qf_le (s ^ 2)) fun x hx => by
      have := out x (not_le.1 hx)
      simp [this]
  · simp only [qf_mul_left_of_mem_K hk]
  · simp only [qf_mul_right_of_mem_K hk]
  · rw [integral_const_mul, inv_mul_cancel₀ m0.ne']
  · simp only [auxGroupFunction_inv]
  · by_contra e
    exact hx (by simp [out x (not_le.1 e)])
  · have e : ∀ x, dL (LL N) ((SymmetricComplexGL N).Y i) (fun x => m⁻¹ * fb ((s ^ 2)⁻¹ * qf x)) x = m⁻¹ * (s ^ 2)⁻¹ * d1 ((s ^ 2)⁻¹ * qf x) * aq (HermitianBasisMatrix₂ i) x :=
      leftDeriv_scaled_bump (hermitian_conjTranspose_Yv i) _ _
    have b := int_bd μ (h := dL (LL N) ((SymmetricComplexGL N).Y i) (fun x => m⁻¹ * fb ((s ^ 2)⁻¹ * qf x))) (isCompact_qf_le (s ^ 2)) mS
      (K := m⁻¹ * (4 * (2 * N + 1) * c / s))
      (fun x hx => by rw [e, d1_zero (u_gt hs (not_le.1 hx))]; simp)
      (fun x hx => by rw [e]; exact bd1 a0 hs hsle c0.le hc i hx)
    refine b.trans ?_
    have e2 : (16 * (2 * (N : ℝ) + 1) ^ 2 + 4 * (2 * N + 1)) * c * (t.card + 1) / s - m⁻¹ * (4 * (2 * N + 1) * c / s) * μ.real {x : GC N | qf x ≤ s ^ 2} =
        ((16 * (2 * (N : ℝ) + 1) ^ 2 + 4 * (2 * N + 1)) * c * (t.card + 1) - 4 * (2 * N + 1) * c * (m⁻¹ * μ.real {x : GC N | qf x ≤ s ^ 2})) / s := by
      field_simp
    have h5 : 4 * (2 * (N : ℝ) + 1) * c * (m⁻¹ * μ.real {x : GC N | qf x ≤ s ^ 2}) ≤ 4 * (2 * N + 1) * c * t.card :=
      mul_le_mul_of_nonneg_left aS (by positivity)
    have h6 : 0 ≤ c * (16 * (2 * (N : ℝ) + 1) ^ 2 * t.card + 16 * (2 * N + 1) ^ 2 + 4 * (2 * N + 1)) := by positivity
    have h7 : 0 ≤ ((16 * (2 * (N : ℝ) + 1) ^ 2 + 4 * (2 * N + 1)) * c * (t.card + 1) - 4 * (2 * N + 1) * c * (m⁻¹ * μ.real {x : GC N | qf x ≤ s ^ 2})) / s :=
      div_nonneg (by nlinarith) hs.le
    linarith
  · have e : ∀ x, dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) (fun x => m⁻¹ * fb ((s ^ 2)⁻¹ * qf x))) x =
        m⁻¹ * (s ^ 2)⁻¹ * (s ^ 2)⁻¹ * d2 ((s ^ 2)⁻¹ * qf x) * aq (HermitianBasisMatrix₂ i) x * aq (HermitianBasisMatrix₂ i) x + m⁻¹ * (s ^ 2)⁻¹ * d1 ((s ^ 2)⁻¹ * qf x) * qfSecondLeftDeriv (HermitianBasisMatrix₂ i) x :=
      lieDeriv_lieDeriv_bump_quadForm (hermitian_conjTranspose_Yv i) _ _
    have b := int_bd μ (h := dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) (fun x => m⁻¹ * fb ((s ^ 2)⁻¹ * qf x)))) (isCompact_qf_le (s ^ 2)) mS
      (K := m⁻¹ * ((16 * (2 * N + 1) ^ 2 + 4 * (2 * N + 1)) * c / s ^ 2))
      (fun x hx => by rw [e, d1_zero (u_gt hs (not_le.1 hx)), d2_zero (u_gt hs (not_le.1 hx))]; simp)
      (fun x hx => by rw [e]; exact bd2 a0 hs hsle c0.le hc i hx)
    refine b.trans ?_
    have e2 : (16 * (2 * (N : ℝ) + 1) ^ 2 + 4 * (2 * N + 1)) * c * (t.card + 1) / s ^ 2 - m⁻¹ * ((16 * (2 * N + 1) ^ 2 + 4 * (2 * N + 1)) * c / s ^ 2) * μ.real {x : GC N | qf x ≤ s ^ 2} =
        ((16 * (2 * (N : ℝ) + 1) ^ 2 + 4 * (2 * N + 1)) * c * (t.card + 1 - m⁻¹ * μ.real {x : GC N | qf x ≤ s ^ 2})) / s ^ 2 := by
      field_simp
    have h7 : 0 ≤ ((16 * (2 * (N : ℝ) + 1) ^ 2 + 4 * (2 * N + 1)) * c * (t.card + 1 - m⁻¹ * μ.real {x : GC N | qf x ≤ s ^ 2})) / s ^ 2 :=
      div_nonneg (mul_nonneg (by positivity) (by linarith)) h2.le
    linarith
end TwistedTraceFormula.ChainKernelAnalysis
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis.QuadraticBumpIntegrability
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ}
theorem smooth_pE {g : GC N → ℂ} (h : IsLocallySmoothRestriction (LL N) g) : IsLocallySmoothRestriction (LL N) (pE w g) :=
  smM fun p q x => (h.mul ((smooth_EE₂ w).comp (enC p q).contDiff)) x
theorem dL_pE_eq_add {g : GC N → ℂ} (h : IsLocallySmoothRestriction (LL N) g) (Z x) :
    dL (LL N) Z (pE w g) x = pE w (dL (LL N) Z g) x + dE w Z * pE w g x := by
  rw [← dLm_eq (smooth_pE h), entrywiseLeftDeriv_pE h]
  simp [pE]
theorem dL_dL_pE {g : GC N → ℂ} (h : IsLocallySmoothRestriction (LL N) g) (Z x) :
    dL (LL N) Z (dL (LL N) Z (pE w g)) x = pE w (dL (LL N) Z (dL (LL N) Z g)) x +
      (2 : ℂ) • (dE w Z * pE w (dL (LL N) Z g) x) + dE w Z * (dE w Z * pE w g x) := by
  have e : dL (LL N) Z (pE w g) = fun x => pE w (dL (LL N) Z g) x + dE w Z * pE w g x := funext (dL_pE_eq_add h Z)
  rw [e, differential_linear (smooth_pE (h.dL Z)) ((smooth_pE h).cm _), dL_pE_eq_add (h.dL Z), dL_const_mul (smooth_pE h), dL_pE_eq_add h, mul_add, two_smul]
  abel
theorem dL_X_eq_zero_of_left_invariant {g : GC N → ℂ} (hk : ∀ u ∈ (SymmetricComplexGL N).K, ∀ x, g (u * x) = g x) (a x) : dL (LL N) ((SymmetricComplexGL N).X a) g x = 0 := by
  simp only [dL]
  have : (fun t => g ((LL N).ex ((SymmetricComplexGL N).X a) t * x)) = fun _ => g x := funext fun t => hk _ ((SymmetricComplexGL N).exK a t) x
  rw [this]; simp
theorem dL_dL_pE_of_isBiinvariantTestScalar {g : GC N → ℂ} (h : BK g) (a x) :
    dL (LL N) ((SymmetricComplexGL N).X a) (dL (LL N) ((SymmetricComplexGL N).X a) (pE w g)) x = dE w ((SymmetricComplexGL N).X a) * (dE w ((SymmetricComplexGL N).X a) * pE w g x) := by
  have e1 : dL (LL N) ((SymmetricComplexGL N).X a) g = fun _ => 0 := funext (dL_X_eq_zero_of_left_invariant h.kl a)
  have e2 : dL (LL N) ((SymmetricComplexGL N).X a) (fun _ : GC N => (0 : ℂ)) = fun _ => 0 := funext fun y => by simp [dL]
  rw [dL_dL_pE h.sm, e1, e2]
  simp [pE]
def M0 (w : (SymmetricComplexGL N).CoefficientSystem δ) : CochainMatrix N δ := (w.cas : ℂ) • 1 - ∑ i, dE w ((SymmetricComplexGL N).Y i) * dE w ((SymmetricComplexGL N).Y i) + ∑ a, dE w ((SymmetricComplexGL N).X a) * dE w ((SymmetricComplexGL N).X a)
theorem lap_eq {g : GC N → ℂ} (h : BK g) (x) : kernelLaplacian w (pE w g) x =
    g x • (M0 w * CochainIndexRep w x) - ∑ i, dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) g) x • ((1 : CochainMatrix N δ) * CochainIndexRep w x) -
      ∑ i, dL (LL N) ((SymmetricComplexGL N).Y i) g x • (((2 : ℂ) • dE w ((SymmetricComplexGL N).Y i)) * CochainIndexRep w x) := by
  simp only [kernelLaplacian, dL_dL_pE_of_isBiinvariantTestScalar h]
  simp only [dL_dL_pE h.sm, M0, pE, Finset.sum_add_distrib, add_mul, sub_mul, Finset.sum_mul, smul_add, smul_sub,
    Finset.smul_sum, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
  rw [smul_comm (w.cas : ℂ)]
  simp only [smul_comm (2 : ℂ)]
  abel
theorem ent {ι X : Type} [Fintype ι] (c0 : ℂ) (A0 A1 : Matrix X X ℂ) (c1 c2 : ι → ℂ) (A2 : ι → Matrix X X ℂ) (P Q : X) {B : ℝ}
    (h0 : ‖A0 P Q‖ ≤ B) (h1 : ‖A1 P Q‖ ≤ B) (h2 : ∀ i, ‖A2 i P Q‖ ≤ B) :
    ‖(c0 • A0 - ∑ i, c1 i • A1 - ∑ i, c2 i • A2 i) P Q‖ ≤ B * (‖c0‖ + ∑ i, ‖c1 i‖ + ∑ i, ‖c2 i‖) := by
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have a0 : ‖c0 * A0 P Q‖ ≤ B * ‖c0‖ := by
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
  have a1 : ‖∑ i, c1 i * A1 P Q‖ ≤ B * ∑ i, ‖c1 i‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have a2 : ‖∑ i, c2 i * A2 i P Q‖ ≤ B * ∑ i, ‖c2 i‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h2 i) (norm_nonneg _)
  calc _ ≤ ‖c0 * A0 P Q - ∑ i, c1 i * A1 P Q‖ + ‖∑ i, c2 i * A2 i P Q‖ := norm_sub_le _ _
    _ ≤ ‖c0 * A0 P Q‖ + ‖∑ i, c1 i * A1 P Q‖ + ‖∑ i, c2 i * A2 i P Q‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by rw [mul_add, mul_add]; gcongr
theorem bdM (w : (SymmetricComplexGL N).CoefficientSystem δ) (M : CochainMatrix N δ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : GC N, qf x ≤ 1 → ∀ P Q, ‖(M * CochainIndexRep w x) P Q‖ ≤ B := by
  have c1 : ∀ P Q, Continuous fun x : GC N => (M * CochainIndexRep w x) P Q := fun P Q => (((smooth_EE₂ w).cm M).comp (enC P Q).contDiff).cont
  have c : Continuous fun x : GC N => ∑ P, ∑ Q, ‖(M * CochainIndexRep w x) P Q‖ :=
    continuous_finsetSum _ fun P _ => continuous_finsetSum _ fun Q _ => (c1 P Q).norm
  obtain ⟨B, hB⟩ := (isCompact_qf_le (N := N) 1).bddAbove_image c.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x hx P Q => ?_⟩
  have h1 : ∑ P, ∑ Q, ‖(M * CochainIndexRep w x) P Q‖ ≤ B := hB ⟨x, hx, rfl⟩
  have h2 : ‖(M * CochainIndexRep w x) P Q‖ ≤ ∑ Q, ‖(M * CochainIndexRep w x) P Q‖ :=
    Finset.single_le_sum (f := fun Q => ‖(M * CochainIndexRep w x) P Q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ Q)
  have h3 : ∑ Q, ‖(M * CochainIndexRep w x) P Q‖ ≤ ∑ P, ∑ Q, ‖(M * CochainIndexRep w x) P Q‖ :=
    Finset.single_le_sum (f := fun P => ∑ Q, ‖(M * CochainIndexRep w x) P Q‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ P)
  exact (h2.trans (h3.trans h1)).trans (le_max_left _ _)
theorem bdAll (w : (SymmetricComplexGL N).CoefficientSystem δ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : GC N, qf x ≤ 1 → ∀ P Q, ‖(M0 w * CochainIndexRep w x) P Q‖ ≤ B ∧ ‖((1 : CochainMatrix N δ) * CochainIndexRep w x) P Q‖ ≤ B ∧
    ∀ i, ‖(((2 : ℂ) • dE w ((SymmetricComplexGL N).Y i)) * CochainIndexRep w x) P Q‖ ≤ B := by
  obtain ⟨B0, p0, q0⟩ := bdM w (M0 w)
  obtain ⟨B1, p1, q1⟩ := bdM w (1 : CochainMatrix N δ)
  choose B2 p2 q2 using fun i => bdM w ((2 : ℂ) • dE w ((SymmetricComplexGL N).Y i))
  have s2 : 0 ≤ ∑ i, B2 i := Finset.sum_nonneg fun i _ => p2 i
  refine ⟨B0 + B1 + ∑ i, B2 i, by positivity, fun x hx P Q => ⟨?_, ?_, fun i => ?_⟩⟩
  · linarith [q0 x hx P Q]
  · linarith [q1 x hx P Q]
  · have := Finset.single_le_sum (f := B2) (fun j _ => p2 j) (Finset.mem_univ i)
    linarith [q2 i x hx P Q]
theorem van {ψ : GC N → ℝ} {c : ℝ} (hψ : ∀ x, ψ x ≠ 0 → qf x ≤ c) (Z x) (h : dL (LL N) Z ψ x ≠ 0) : qf x ≤ c := by
  by_contra e
  refine h (dL_eq_zero_of_eventually_eq_zero ?_ Z)
  filter_upwards [(isOpen_lt continuous_const continuous_qf₂).mem_nhds (not_le.1 e)] with y hy
  by_contra e2
  exact absurd (hψ y e2) (not_le.2 hy)
theorem dLo {ψ : GC N → ℝ} (h : IsLocallySmoothRestriction (LL N) ψ) (Z x) : dL (LL N) Z (fun x => (ψ x : ℂ)) x = ((dL (LL N) Z ψ x : ℝ) : ℂ) :=
  dL_continuousLinearMap_comp h Complex.ofRealCLM Z x
theorem lieDeriv_lieDeriv_ofReal {ψ : GC N → ℝ} (h : IsLocallySmoothRestriction (LL N) ψ) (Z x) :
    dL (LL N) Z (dL (LL N) Z (fun x => (ψ x : ℂ))) x = ((dL (LL N) Z (dL (LL N) Z ψ) x : ℝ) : ℂ) := by
  have e : dL (LL N) Z (fun x => (ψ x : ℂ)) = fun x => ((dL (LL N) Z ψ x : ℝ) : ℂ) := funext (dLo h Z)
  rw [e]; exact dLo (h.dL Z) Z x
theorem integrable_abs_of_support_le (μ : Measure (GC N)) [μ.IsHaarMeasure] {ψ : GC N → ℝ} {c : ℝ} (h : Continuous ψ) (hψ : ∀ x, ψ x ≠ 0 → qf x ≤ c) :
    Integrable (fun x => |ψ x|) μ :=
  (h.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_qf_le c) fun x hx => by
    by_contra e
    exact hx (hψ x e))).abs
end TwistedTraceFormula.ChainKernelAnalysis.QuadraticBumpIntegrability
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.ChainKernelAnalysis
open UnitaryBaseChange UnitaryBaseChange.Sy TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.ChainKernelAnalysis.MatrixFrobeniusNorm TwistedTraceFormula.ChainKernelAnalysis.QuadraticBumpIntegrability
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
theorem QuadraticBumpIntegrability.integral_norm_kernelLaplacian_entry_le (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] {C B s : ℝ} {φ : GC N → ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x : GC N, qf x ≤ 1 → ∀ P Q, ‖(M0 w * CochainIndexRep w x) P Q‖ ≤ B ∧ ‖((1 : CochainMatrix N δ) * CochainIndexRep w x) P Q‖ ≤ B ∧
      ∀ i, ‖(((2 : ℂ) • dE w ((SymmetricComplexGL N).Y i)) * CochainIndexRep w x) P Q‖ ≤ B)
    (hs : 0 < s) (hs1 : s ≤ 1) (bk : BK (fun x => (φ x : ℂ))) (pos : ∀ x, 0 ≤ φ x) (one : ∫ x, φ x ∂μ = 1)
    (sup : ∀ x, φ x ≠ 0 → qf x ≤ s ^ 2) (d1 : ∀ i, ∫ x, |dL (LL N) ((SymmetricComplexGL N).Y i) φ x| ∂μ ≤ C / s)
    (d2 : ∀ i, ∫ x, |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x| ∂μ ≤ C / s ^ 2) (P Q : CochainIndex N δ) :
    ∫ x, ‖kernelLaplacian w (pE w fun x => (φ x : ℂ)) x P Q‖ ∂μ ≤ B * (1 + Fintype.card (ιP N) * (C / s ^ 2) + Fintype.card (ιP N) * (C / s)) := by
  have sφ : IsLocallySmoothRestriction (LL N) φ := by simpa using bk.sm.comp Complex.reCLM.contDiff
  have v1 : ∀ i x, dL (LL N) ((SymmetricComplexGL N).Y i) φ x ≠ 0 → qf x ≤ s ^ 2 := fun i => van sup _
  have v2 : ∀ i x, dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x ≠ 0 → qf x ≤ s ^ 2 := fun i => van (v1 i) _
  have i0 : Integrable (fun x => |φ x|) μ := integrable_abs_of_support_le μ sφ.cont sup
  have i1 : ∀ i, Integrable (fun x => |dL (LL N) ((SymmetricComplexGL N).Y i) φ x|) μ := fun i => integrable_abs_of_support_le μ (sφ.dL _).cont (v1 i)
  have i2 : ∀ i, Integrable (fun x => |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x|) μ :=
    fun i => integrable_abs_of_support_le μ ((sφ.dL _).dL _).cont (v2 i)
  have s2 : s ^ 2 ≤ 1 := by nlinarith
  have pt : ∀ x, ‖kernelLaplacian w (pE w fun x => (φ x : ℂ)) x P Q‖ ≤ B * (|φ x| + ∑ i, |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x| +
      ∑ i, |dL (LL N) ((SymmetricComplexGL N).Y i) φ x|) := fun x => by
    rw [lap_eq bk x]
    simp only [lieDeriv_lieDeriv_ofReal sφ, dLo sφ]
    by_cases hx : qf x ≤ 1
    · obtain ⟨b0, b1, b2⟩ := hB x hx P Q
      have := ent (φ x : ℂ) (M0 w * CochainIndexRep w x) ((1 : CochainMatrix N δ) * CochainIndexRep w x) (fun i => ((dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x : ℝ) : ℂ))
        (fun i => ((dL (LL N) ((SymmetricComplexGL N).Y i) φ x : ℝ) : ℂ)) (fun i => ((2 : ℂ) • dE w ((SymmetricComplexGL N).Y i)) * CochainIndexRep w x) P Q b0 b1 b2
      simp only [Complex.norm_real, Real.norm_eq_abs] at this
      exact this
    · have z0 : φ x = 0 := by
        by_contra e
        exact hx ((sup x e).trans s2)
      have z1 : ∀ i, dL (LL N) ((SymmetricComplexGL N).Y i) φ x = 0 := fun i => by
        by_contra e
        exact hx ((v1 i x e).trans s2)
      have z2 : ∀ i, dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x = 0 := fun i => by
        by_contra e
        exact hx ((v2 i x e).trans s2)
      simp [z0, z1, z2]
  have I2 : Integrable (fun x => ∑ i, |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x|) μ := integrable_finsetSum _ fun i _ => i2 i
  have I1 : Integrable (fun x => ∑ i, |dL (LL N) ((SymmetricComplexGL N).Y i) φ x|) μ := integrable_finsetSum _ fun i _ => i1 i
  have I02 : Integrable (fun x => |φ x| + ∑ i, |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x|) μ := i0.add I2
  have iR : Integrable (fun x => B * (|φ x| + ∑ i, |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x| +
      ∑ i, |dL (LL N) ((SymmetricComplexGL N).Y i) φ x|)) μ :=
    (I02.add I1).const_mul B
  have e : ∫ x, B * (|φ x| + ∑ i, |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x| + ∑ i, |dL (LL N) ((SymmetricComplexGL N).Y i) φ x|) ∂μ =
      B * (1 + ∑ i, ∫ x, |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x| ∂μ + ∑ i, ∫ x, |dL (LL N) ((SymmetricComplexGL N).Y i) φ x| ∂μ) := by
    rw [integral_const_mul, integral_add I02 I1, integral_add i0 I2, integral_finsetSum _ fun i _ => i2 i, integral_finsetSum _ fun i _ => i1 i]
    simp only [abs_of_nonneg (pos _), one]
  have m : ∫ x, ‖kernelLaplacian w (pE w fun x => (φ x : ℂ)) x P Q‖ ∂μ ≤ _ :=
    integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) iR (.of_forall pt)
  rw [e] at m
  refine m.trans (mul_le_mul_of_nonneg_left ?_ hB0)
  have a2 : ∑ i, ∫ x, |dL (LL N) ((SymmetricComplexGL N).Y i) (dL (LL N) ((SymmetricComplexGL N).Y i) φ) x| ∂μ ≤ Fintype.card (ιP N) * (C / s ^ 2) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => d2 i
  have a1 : ∑ i, ∫ x, |dL (LL N) ((SymmetricComplexGL N).Y i) φ x| ∂μ ≤ Fintype.card (ιP N) * (C / s) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => d1 i
  linarith
theorem laplacianBumpL1Bound_holds : ∀ N, LaplacianBumpL1Bound N := by
  intro N δ _ _ w μ hμ C hC
  have := hμ
  obtain ⟨B, B0, hB⟩ := QuadraticBumpIntegrability.bdAll w
  set n : ℝ := (Fintype.card (ιP N) : ℝ) with hn
  set c : ℝ := (Fintype.card (CochainIndex N δ) : ℝ) with hc
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨c * c * (B * (1 + 2 * n * C)) + 1, by positivity, fun s φ hs hs1 bk pos one sup d1 d2 => ?_⟩
  have e := fun P Q => QuadraticBumpIntegrability.integral_norm_kernelLaplacian_entry_le w μ B0 hB hs hs1 bk pos one sup d1 d2 P Q
  have h2 : 0 < s ^ 2 := by positivity
  have u1 : 1 ≤ 1 / s ^ 2 := by rw [le_div_iff₀ h2]; nlinarith
  have v1 : 1 / s ≤ 1 / s ^ 2 := by
    rw [div_le_div_iff₀ hs h2]; nlinarith
  have hT : 1 + n * (C / s ^ 2) + n * (C / s) ≤ (1 + 2 * n * C) * (1 / s ^ 2) := by
    have p : 0 ≤ n * C := by positivity
    have f1 : n * (C / s ^ 2) = n * C * (1 / s ^ 2) := by ring
    have f2 : n * (C / s) = n * C * (1 / s) := by ring
    rw [f1, f2]
    nlinarith [mul_le_mul_of_nonneg_left v1 p]
  have hL : L1K μ (kernelLaplacian w (pE w fun x => (φ x : ℂ))) ≤ c * c * (B * (1 + n * (C / s ^ 2) + n * (C / s))) := by
    rw [L1K]
    calc _ ≤ ∑ _P : CochainIndex N δ, ∑ _Q : CochainIndex N δ, B * (1 + n * (C / s ^ 2) + n * (C / s)) :=
          Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q _ => e P Q
      _ = _ := by simp [hc, mul_assoc]
  refine hL.trans ?_
  have k : 0 ≤ c * c * B := by positivity
  have h3 := mul_le_mul_of_nonneg_left hT k
  have f : (c * c * (B * (1 + 2 * n * C)) + 1) / s ^ 2 = c * c * B * ((1 + 2 * n * C) * (1 / s ^ 2)) + 1 / s ^ 2 := by ring
  have g : c * c * (B * (1 + n * (C / s ^ 2) + n * (C / s))) = c * c * B * (1 + n * (C / s ^ 2) + n * (C / s)) := by ring
  rw [f, g]
  have : 0 < 1 / s ^ 2 := by positivity
  linarith
end TwistedTraceFormula.ChainKernelAnalysis
end
end
