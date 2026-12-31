import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ProductCochainKernel
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ}
  {δ : Type} [Fintype δ] [DecidableEq δ]
variable (S) in
def entrywiseRightDerivative {X : Type} (i : ι) (b : G → Matrix X X ℂ) (g : G) : Matrix X X ℂ :=
  of fun P Q => deriv (fun t => b (g * S.ex (S.Y i) t) P Q) 0
variable (S) in
def dLg {X : Type} (i : ι) (b : G → Matrix X X ℂ) (g : G) : Matrix X X ℂ :=
  of fun P Q => deriv (fun t => b (S.ex (S.Y i) t * g) P Q) 0
def chainDefectKernel (w : S.CoefficientSystem δ) (b : G → Matrix (Finset ι × δ) (Finset ι × δ) ℂ) (g : G) :
    Matrix (Finset ι × δ) (Finset ι × δ) ℂ := ∑ i,
  ((-((eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ)) * dLg S i b g) + (eps ℂ i ⊗ₖ w.dW (S.Y i)) * b g) -
    (-(entrywiseRightDerivative S i b g * (eps ℂ i ⊗ₖ (1 : Matrix δ δ ℂ))) + b g * (eps ℂ i ⊗ₖ w.dW (S.Y i))))
end UnitaryTraceFormula.ProductCochainKernel
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ProductCochainKernel
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
section
variable {X : Type} [Fintype X] [DecidableEq X]
def tb (y x : X → SmoothVectors₄ S π) (g : G) : Matrix X X ℂ →ₗ[ℂ] ℂ where
  toFun C := ∑ p, ∑ q, C p q * ⟪(y p).1, π.ρ g (x q).1⟫_ℂ
  map_add' C C' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c C := by simp [Finset.mul_sum, mul_assoc]
theorem tb_eq_sum_inner (y x : X → SmoothVectors₄ S π) (g C) : tb y x g C = ∑ p, ∑ q, C p q * ⟪(y p).1, π.ρ g (x q).1⟫_ℂ := rfl
theorem tb_add_right (y u v : X → SmoothVectors₄ S π) (g C) : tb y (u + v) g C = tb y u g C + tb y v g C := by
  simp [tb_eq_sum_inner, map_add, inner_add_right, mul_add, Finset.sum_add_distrib]
theorem tb_add_left (y y' x : X → SmoothVectors₄ S π) (g C) : tb (y + y') x g C = tb y x g C + tb y' x g C := by
  simp [tb_eq_sum_inner, inner_add_left, mul_add, Finset.sum_add_distrib]
theorem tb_sub_left (y y' x : X → SmoothVectors₄ S π) (g C) : tb (y - y') x g C = tb y x g C - tb y' x g C := by
  simp [tb_eq_sum_inner, inner_sub_left, mul_sub, Finset.sum_sub_distrib]
theorem tb_zero_right (y : X → SmoothVectors₄ S π) (g C) : tb y 0 g C = 0 := by simp [tb_eq_sum_inner]
theorem tb_zero_left (x : X → SmoothVectors₄ S π) (g C) : tb 0 x g C = 0 := by simp [tb_eq_sum_inner]
theorem tb_sum_right {J : Type} (s : Finset J) (y : X → SmoothVectors₄ S π) (u : J → X → SmoothVectors₄ S π) (g C) :
    tb y (∑ j ∈ s, u j) g C = ∑ j ∈ s, tb y (u j) g C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tb_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tb_add_right, ih]
theorem tb_sum_left {J : Type} (s : Finset J) (x : X → SmoothVectors₄ S π) (u : J → X → SmoothVectors₄ S π) (g C) :
    tb (∑ j ∈ s, u j) x g C = ∑ j ∈ s, tb (u j) x g C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tb_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, tb_add_left, ih]
theorem tb_tenC_right (M : Matrix X X ℂ) (y x : X → SmoothVectors₄ S π) (g C) : tb y (matrixTensorOperator M 1 x) g C = tb y x g (C * M) := by
  simp only [tb_eq_sum_inner, matrixTensorOperator_apply, Module.End.one_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, inner_sum,
    inner_smul_right, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
theorem tb_tenC_left (M : Matrix X X ℂ) (y x : X → SmoothVectors₄ S π) (g C) : tb (matrixTensorOperator M 1 y) x g C = tb y x g (Mᴴ * C) := by
  simp only [tb_eq_sum_inner, matrixTensorOperator_apply, Module.End.one_apply, Submodule.coe_sum, Submodule.coe_smul, sum_inner,
    inner_smul_left, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, conjTranspose_apply]
  refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => Finset.sum_comm)).trans (Eq.trans ?_ Finset.sum_comm)
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [starRingEnd_apply]; ring
end
variable {b : G → Matrix (Finset ι × δ) (Finset ι × δ) ℂ}
theorem hasDerivAt_pairing_right_translate (hb : ∀ p q, IsLocallySmooth S.toLG fun g => b g p q) (i : ι) (y x : Finset ι × δ → SmoothVectors₄ S π) (g : G) :
    HasDerivAt (fun t => tb y x (g * S.ex (S.Y i) t) (b (g * S.ex (S.Y i) t)))
      (tb y x g (entrywiseRightDerivative S i b g) + tb y (PP _ _ (D S π (S.Y i)) x) g (b g)) 0 := by
  simp only [tb_eq_sum_inner]
  have h : ∀ p q, HasDerivAt (fun t => b (g * S.ex (S.Y i) t) p q * ⟪(y p).1, π.ρ (g * S.ex (S.Y i) t) (x q).1⟫_ℂ)
      (entrywiseRightDerivative S i b g p q * ⟪(y p).1, π.ρ g (x q).1⟫_ℂ + b g p q * ⟪(y p).1, π.ρ g (PP _ _ (D S π (S.Y i)) x q).1⟫_ℂ) 0 := fun p q => by
    have h1 := (hb p q).hR (S.Y i) g
    have h2 := cL (innerSL ℂ (y p).1) (hD (x q).2 (S.Y i) g)
    refine (h1.fun_mul h2).congr_deriv ?_
    simp only [S.toLG.ex_zero, mul_one, PP_apply₂, D_coe]; rfl
  refine (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => h p q).congr_deriv ?_
  simp only [Finset.sum_add_distrib]
theorem hasDerivAt_pairing_left_translate (hb : ∀ p q, IsLocallySmooth S.toLG fun g => b g p q) (i : ι) (y x : Finset ι × δ → SmoothVectors₄ S π) (g : G) :
    HasDerivAt (fun t => tb y x (S.ex (S.Y i) t * g) (b (S.ex (S.Y i) t * g)))
      (tb y x g (dLg S i b g) - tb (PP _ _ (D S π (S.Y i)) y) x g (b g)) 0 := by
  simp only [tb_eq_sum_inner]
  have h : ∀ p q, HasDerivAt (fun t => b (S.ex (S.Y i) t * g) p q * ⟪(y p).1, π.ρ (S.ex (S.Y i) t * g) (x q).1⟫_ℂ)
      (dLg S i b g p q * ⟪(y p).1, π.ρ g (x q).1⟫_ℂ - b g p q * ⟪(PP _ _ (D S π (S.Y i)) y p).1, π.ρ g (x q).1⟫_ℂ) 0 := fun p q => by
    have h1 := (hb p q).hL (S.Y i) g
    have h2 := cL (innerSL ℂ (y p).1) (hD0 (rho_mem (x q).2 g) (S.Y i))
    simp only [← π.mul] at h2
    refine (h1.fun_mul h2).congr_deriv ?_
    have e : ⟪S.DL π (S.Y i) (y p).1, π.ρ g (x q).1⟫_ℂ = -⟪(y p).1, S.DL π (S.Y i) (π.ρ g (x q).1)⟫_ℂ :=
      skew (S := S) (π := π) (S.Y i) (y p) ⟨π.ρ g (x q).1, rho_mem (x q).2 g⟩
    simp only [S.toLG.ex_zero, one_mul, PP_apply₂, D_coe]
    rw [e, mul_neg, sub_neg_eq_add]; rfl
  refine (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => h p q).congr_deriv ?_
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
theorem locallySmooth_kernelPairing (hb : ∀ p q, IsLocallySmooth S.toLG fun g => b g p q) (y x : Finset ι × δ → SmoothVectors₄ S π) :
    IsLocallySmooth S.toLG fun g => tb y x g (b g) := by
  simp only [tb_eq_sum_inner]
  refine IsLocallySmooth.sum _ fun p => IsLocallySmooth.sum _ fun q => IsLocallySmooth.comp2 (hb p q) (x q).2
    (Θ := fun z => z.1 * ⟪(y p).1, z.2⟫_ℂ) ?_
  exact contDiff_fst.mul (contDiff_const.inner ℂ contDiff_snd)
theorem F_cs (hc : HasCompactSupport b) (y x : Finset ι × δ → SmoothVectors₄ S π) : HasCompactSupport fun g => tb y x g (b g) :=
  hc.mono fun g hg h0 => hg (by simp only [h0, map_zero])
variable {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem tb_pointwise_chainDefect (hb : ∀ p q, IsLocallySmooth S.toLG fun g => b g p q) (y x : Finset ι × δ → SmoothVectors₄ S π) (g : G) :
    tb y (dd π w x) g (b g) - tb (ds π w y) x g (b g) = ∑ i, (RightDerivative₂ S.toLG (S.Y i) (fun g => tb y (LeftKroneckerOperator _ _ (eps ℂ i) x) g (b g)) g -
      LeftDerivative₂ S.toLG (S.Y i) (fun g => tb (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ y) x g (b g)) g) - tb y x g (chainDefectKernel w b g) := by
  have hR := fun i => (hasDerivAt_pairing_right_translate hb i y (LeftKroneckerOperator _ _ (eps ℂ i) x) g).deriv
  have hL := fun i => (hasDerivAt_pairing_left_translate hb i (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ y) x g).deriv
  have eR : ∀ i, RightDerivative₂ S.toLG (S.Y i) (fun g => tb y (LeftKroneckerOperator _ _ (eps ℂ i) x) g (b g)) g =
      tb y (LeftKroneckerOperator _ _ (eps ℂ i) x) g (entrywiseRightDerivative S i b g) + tb y (PP _ _ (D S π (S.Y i)) (LeftKroneckerOperator _ _ (eps ℂ i) x)) g (b g) := hR
  have eL : ∀ i, LeftDerivative₂ S.toLG (S.Y i) (fun g => tb (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ y) x g (b g)) g =
      tb (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ y) x g (dLg S i b g) - tb (PP _ _ (D S π (S.Y i)) (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ y)) x g (b g) := hL
  have e1 : ∀ i, tb y (WW _ _ (w.dW (S.Y i)) (LeftKroneckerOperator _ _ (eps ℂ i) x)) g (b g) =
      tb y x g (b g * (eps ℂ i ⊗ₖ w.dW (S.Y i))) := fun i => by
    rw [rightKroneckerOperator_eq, leftKroneckerOperator_eq, tb_tenC_right, tb_tenC_right, mul_assoc, ← mul_kronecker_mul]; simp
  have e2 : ∀ i, tb (WW _ _ (w.dW (S.Y i)) (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ y)) x g (b g) =
      tb y x g ((eps ℂ i ⊗ₖ w.dW (S.Y i)) * b g) := fun i => by
    rw [rightKroneckerOperator_eq, leftKroneckerOperator_eq, tb_tenC_left, tb_tenC_left, ← mul_assoc, conjTranspose_kronecker, conjTranspose_kronecker, w.herm,
      conjTranspose_conjTranspose, conjTranspose_one, conjTranspose_one, ← mul_kronecker_mul]; simp
  have e3 : ∀ i, tb y (LeftKroneckerOperator _ _ (eps ℂ i) x) g (entrywiseRightDerivative S i b g) = tb y x g (entrywiseRightDerivative S i b g * (eps ℂ i ⊗ₖ 1)) := fun i => by
    rw [leftKroneckerOperator_eq, tb_tenC_right]
  have e4 : ∀ i, tb (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ y) x g (dLg S i b g) = tb y x g ((eps ℂ i ⊗ₖ 1) * dLg S i b g) := fun i => by
    rw [leftKroneckerOperator_eq, tb_tenC_left, conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one]
  simp only [dd_eq_sum_aa, ds_eq_sum, aa, bb, LinearMap.add_apply, LinearMap.sub_apply, tb_sum_right, tb_sum_left, tb_add_right, tb_sub_left, eR, eL,
    e1, e2, e3, e4, chainDefectKernel, map_sum, map_sub, map_add, map_neg]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem integral_tb_dd_eq_integral_tb_ds (hb : ∀ p q, IsLocallySmooth S.toLG fun g => b g p q) (hc : HasCompactSupport b) (h0 : ∀ g, chainDefectKernel w b g = 0)
    (y x : Finset ι × δ → SmoothVectors₄ S π) : ∫ g, tb y (dd π w x) g (b g) ∂μ = ∫ g, tb (ds π w y) x g (b g) ∂μ := by
  have iF : ∀ y x : Finset ι × δ → SmoothVectors₄ S π, Integrable (fun g => tb y x g (b g)) μ := fun y x =>
    (locallySmooth_kernelPairing hb y x).cont.integrable_of_hasCompactSupport (F_cs hc y x)
  have iR := fun i => (locallySmooth_kernelPairing hb y (LeftKroneckerOperator _ _ (eps ℂ i) x)).integral_rightDeriv_eq_zero μ (F_cs hc _ _) (S.Y i)
  have iL := fun i => (locallySmooth_kernelPairing hb (LeftKroneckerOperator _ _ (eps ℂ i)ᴴ y) x).integral_leftDerivative_eq_zero μ (F_cs hc _ _) (S.Y i)
  rw [← sub_eq_zero, ← integral_sub (iF _ _) (iF _ _)]
  simp only [tb_pointwise_chainDefect w hb, h0, map_zero, sub_zero]
  refine (integral_finsetSum _ fun i _ => (iR i).1.sub (iL i).1).trans ?_
  exact Finset.sum_eq_zero fun i _ => (integral_sub (iR i).1 (iL i).1).trans (by rw [(iR i).2, (iL i).2, sub_zero])
end UnitaryTraceFormula.ProductCochainKernel
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ProductCochainKernel
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G}
  {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
def CochainKernelOperator (π : UnitaryContinuousRep G) (μ : Measure G) {X : Type} [Fintype X] (b : G → Matrix X X ℂ) : Module.End ℂ (X → π.E) :=
  LinearMap.pi fun p => ∑ q, (SimpleTraceFormula.Op π μ (fun x => b x p q)).toLinearMap ∘ₗ LinearMap.proj q
variable {μ : Measure G} {b : G → Matrix (Finset ι × δ) (Finset ι × δ) ℂ}
theorem Tk_apply_eq_sum_integral {X : Type} [Fintype X] {b : G → Matrix X X ℂ} (hi : ∀ p q, Integrable (fun g => b g p q) μ) (x p) :
    CochainKernelOperator π μ b x p = ∑ q, ∫ g, b g p q • π.ρ g (x q) ∂μ := by
  simp only [CochainKernelOperator, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, SimpleTraceFormula.Op, dif_pos (hi p q)]; rfl
theorem ip_Tk_eq_integral_tb (hi : ∀ p q, Integrable (fun g => b g p q) μ) (y x : Finset ι × δ → SmoothVectors₄ S π) :
    ip (val y) (CochainKernelOperator π μ b (val x)) = ∫ g, tb y x g (b g) ∂μ := by
  have i0 := fun p q => π.op_int (hi p q) (x q).1
  have i1 : ∀ p q, Integrable (fun g => b g p q * ⟪(y p).1, π.ρ g (x q).1⟫_ℂ) μ := fun p q => by
    have h2 : Integrable (fun g => ⟪(y p).1, b g p q • π.ρ g (x q).1⟫_ℂ) μ := (i0 p q).const_inner _
    simpa only [inner_smul_right] using h2
  simp only [ip_eq_sum_inner, Tk_apply_eq_sum_integral hi, inner_sum, val_ap, ← integral_inner (i0 _ _), tb_eq_sum_inner, inner_smul_right]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => i1 p q]
  exact Finset.sum_congr rfl fun p _ => (integral_finsetSum _ fun q _ => i1 p q).symm
theorem eq_dd_of_val_eq_Tk [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (hi : ∀ p q, Integrable (fun g => b g p q) μ)
    (hb : ∀ p q, IsLocallySmooth S.toLG fun g => b g p q) (hc : HasCompactSupport b) (h0 : ∀ g, chainDefectKernel w b g = 0)
    {x x' z : Finset ι × δ → SmoothVectors₄ S π} (h : val x' = CochainKernelOperator π μ b (val x)) (h' : val z = CochainKernelOperator π μ b (val (dd π w x))) :
    z = dd π w x' := eq_of_ip_sub_eq (by
  generalize z - dd π w x' = y
  rw [ip_conj_symm₂ y, ip_conj_symm₂ y, ip_dd_eq_ip_ds]
  exact congrArg _ (show ip (val y) (val z) = ip (val (ds π w y)) (val x') by
    rw [h, h', ip_Tk_eq_integral_tb hi, ip_Tk_eq_integral_tb hi, integral_tb_dd_eq_integral_tb_ds w hb hc h0]))
theorem Tk_mem_Co [μ.IsHaarMeasure] (hi : ∀ p q, Integrable (fun g => b g p q) μ)
    (eqL : ∀ k ∈ S.K, ∀ g, b (k * g) = (LC S k ⊗ₖ w.W k) * b g) (x) : CochainKernelOperator π μ b x ∈ w.RelativeLieCochains π :=
  (mem_Co w).2 fun k hk => funext fun p => by
    have i0 := fun q r => π.op_int (hi q r) (x r)
    simp only [matrixTensorOperator_apply, Tk_apply_eq_sum_integral hi, map_sum, Finset.smul_sum, rE_apply₂]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    have e : ∀ q, (LC S k ⊗ₖ w.W k) p q • (π.ρ k) (∫ g, b g q r • π.ρ g (x r) ∂μ) =
        ∫ g, ((LC S k ⊗ₖ w.W k) p q * b g q r) • π.ρ (k * g) (x r) ∂μ := fun q => by
      have := (π.L k).integral_comp_comm (i0 q r)
      simp only [UnitaryContinuousRep.L_apply] at this
      rw [← this, ← integral_smul]
      refine integral_congr_ae (.of_forall fun g => ?_)
      simp only [map_smul, π.mul, smul_smul]
    have i1 : ∀ q, Integrable (fun g => ((LC S k ⊗ₖ w.W k) p q * b g q r) • π.ρ (k * g) (x r)) μ := fun q => by
      have := ((π.L k).integrable_comp (i0 q r)).smul ((LC S k ⊗ₖ w.W k) p q)
      refine this.congr (.of_forall fun g => ?_)
      simp only [Pi.smul_apply, Function.comp, UnitaryContinuousRep.L_apply, map_smul, π.mul, smul_smul]
    simp only [e]
    rw [← integral_finsetSum _ fun q _ => i1 q]
    rw [← integral_mul_left_eq_self (fun g => b g p r • π.ρ g (x r)) k]
    refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [eqL k hk, Matrix.mul_apply, Finset.sum_smul]
theorem map_op_eq_sum_Tk_single (hi : ∀ p q, Integrable (fun g => b g p q) μ) {a : G → ℂ} (h : Integrable a μ)
    (ha : ∀ g, a g = ((sC S ⊗ₖ w.I) * b g).trace) (M : π.E →L[ℂ] π.E) (v) :
    M (π.op μ h v) = ∑ p, w.sθ M.toLinearMap (CochainKernelOperator π μ b (Pi.single p v)) p := by
  have i0 := fun p q => π.op_int (hi p q) v
  have : ∀ p q, CochainKernelOperator π μ b (Pi.single p v) q = ∫ g, b g q p • π.ρ g v ∂μ := fun p q => by
    rw [Tk_apply_eq_sum_integral hi, Finset.sum_eq_single p (fun r _ hr => by simp [hr]) (by simp)]; simp
  simp only [sθ_eq, matrixTensorOperator_apply, this, ← map_smul M.toLinearMap, ← map_sum, ← integral_smul]
  refine congrArg M ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl fun p _ => (integral_finsetSum _ fun q _ => (i0 q p).fun_smul _))
  refine Eq.trans ?_ (integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (i0 q p).fun_smul _)
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [ha g]
  simp [trace, Matrix.mul_apply]
end UnitaryTraceFormula.ProductCochainKernel
end
end
