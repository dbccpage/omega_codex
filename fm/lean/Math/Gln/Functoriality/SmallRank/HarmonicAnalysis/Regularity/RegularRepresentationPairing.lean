import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.ModulusOfContinuity
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Centrality
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.ActionOnCochains
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.Smoothing
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryTraceFormula.RegularRepresentationPairing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.NelsonBound TwistedTraceFormula.CompactAveragingDensity
variable {N : ℕ} (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
instance ir : μ.InnerRegularCompactLTTop := by
  have : μ.Regular := inferInstance
  infer_instance
def rm (g : GC N) : C(GC N, GC N) := ⟨fun y => y * g, by fun_prop⟩
theorem mp (g : GC N) : MeasurePreserving (rm g) μ μ := measurePreserving_mul_right μ g
theorem continuous_right_mul_map : Continuous (rm : GC N → C(GC N, GC N)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    show Continuous fun p : GC N × GC N => p.2 * p.1
    fun_prop)
def rI (g : GC N) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (rm g) (mp μ g)
theorem rI_ae_eq_comp_mul_right (g : GC N) (φ : Lp ℂ 2 μ) : rI μ g φ =ᵐ[μ] fun y => φ (y * g) :=
  Lp.coeFn_compMeasurePreserving φ (mp μ g)
theorem rightRegular_mul (g h : GC N) (φ : Lp ℂ 2 μ) : rI μ (g * h) φ = rI μ g (rI μ h φ) := by
  apply Lp.ext
  have a1 := rI_ae_eq_comp_mul_right μ (g * h) φ
  have a2 := rI_ae_eq_comp_mul_right μ g (rI μ h φ)
  have a3 := (mp μ g).quasiMeasurePreserving.ae_eq_comp (rI_ae_eq_comp_mul_right μ h φ)
  have a4 : (fun y => (rI μ h φ : GC N → ℂ) (y * g)) =ᵐ[μ] fun y => φ (y * (g * h)) :=
    a3.trans (.of_forall fun y => by simp [rm, mul_assoc])
  exact a1.trans (a2.trans a4).symm
theorem rightRegular_one (φ : Lp ℂ 2 μ) : rI μ 1 φ = φ := by
  apply Lp.ext
  exact (rI_ae_eq_comp_mul_right μ 1 φ).trans (.of_forall fun y => by simp)
def rho : GC N →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun g := { toLinearEquiv := LinearEquiv.ofLinearMap (rI μ g).toLinearMap (rI μ g⁻¹).toLinearMap
                 (LinearMap.ext fun φ => by simp [← rightRegular_mul, rightRegular_one])
                 (LinearMap.ext fun φ => by simp [← rightRegular_mul, rightRegular_one])
               norm_map' := (rI μ g).norm_map }
  map_one' := LinearIsometryEquiv.ext fun φ => rightRegular_one μ φ
  map_mul' g h := LinearIsometryEquiv.ext fun φ => rightRegular_mul μ g h φ
theorem rho_ap (g : GC N) (φ : Lp ℂ 2 μ) : rho μ g φ = rI μ g φ := rfl
def RR : UnitaryContinuousRep (GC N) where
  E := Lp ℂ 2 μ
  nac := inferInstance
  innerProductStructure := inferInstance
  cpl := inferInstance
  ρ := rho μ
  cont φ := by
    have := Continuous.compMeasurePreservingLp (μ := μ) (ν := μ) (f := fun _ : GC N => φ) (g := rm) continuous_const continuous_right_mul_map
      (fun g => mp μ g) (by simp)
    exact this
abbrev IsContinuousCompactSupport₁₀ (u : GC N → ℂ) : Prop := Continuous u ∧ HasCompactSupport u
variable {μ} {u v c : GC N → ℂ}
theorem IsContinuousCompactSupport₁₀.mem (μ : Measure (GC N)) [μ.IsHaarMeasure] (h : IsContinuousCompactSupport₁₀ u) : MemLp u 2 μ := h.1.memLp_of_hasCompactSupport h.2
variable (μ)
def compactSupportToL2 (u : GC N → ℂ) (h : IsContinuousCompactSupport₁₀ u) : Lp ℂ 2 μ := (h.mem μ).toLp u
theorem tL_ae_eq (h : IsContinuousCompactSupport₁₀ u) : compactSupportToL2 μ u h =ᵐ[μ] u := MemLp.coeFn_toLp _
theorem tL_eq_of_eq (e : u = v) (h : IsContinuousCompactSupport₁₀ u) (h' : IsContinuousCompactSupport₁₀ v) : compactSupportToL2 μ u h = compactSupportToL2 μ v h' := by subst e; rfl
theorem IsContinuousCompactSupport₁₀.rt (h : IsContinuousCompactSupport₁₀ u) (g : GC N) : IsContinuousCompactSupport₁₀ fun y => u (y * g) :=
  ⟨h.1.comp (by fun_prop), h.2.comp_homeomorph (Homeomorph.mulRight g)⟩
theorem IsContinuousCompactSupport₁₀.add (h : IsContinuousCompactSupport₁₀ u) (h' : IsContinuousCompactSupport₁₀ v) : IsContinuousCompactSupport₁₀ (u + v) := ⟨h.1.add h'.1, h.2.add h'.2⟩
theorem IsContinuousCompactSupport₁₀.smul {u : GC N → ℂ} (a : ℂ) (h : IsContinuousCompactSupport₁₀ u) : IsContinuousCompactSupport₁₀ (a • u) := ⟨continuous_const.smul h.1, h.2.smul_left (f := fun _ => a)⟩
theorem IsContinuousCompactSupport₁₀.zero : IsContinuousCompactSupport₁₀ (0 : GC N → ℂ) := ⟨continuous_const, HasCompactSupport.zero⟩
theorem IsContinuousCompactSupport₁₀.sum {ι : Type} (s : Finset ι) {f : ι → GC N → ℂ} (h : ∀ i, IsContinuousCompactSupport₁₀ (f i)) : IsContinuousCompactSupport₁₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsContinuousCompactSupport₁₀.zero
  | insert x s hx ih => rw [Finset.sum_insert hx]; exact (h x).add ih
theorem tL_zero_eq_zero (h : IsContinuousCompactSupport₁₀ (0 : GC N → ℂ)) : compactSupportToL2 μ 0 h = 0 := by
  apply Lp.ext
  exact (tL_ae_eq μ h).trans (Lp.coeFn_zero _ _ _).symm
theorem toL2_add (h : IsContinuousCompactSupport₁₀ u) (h' : IsContinuousCompactSupport₁₀ v) (h2 : IsContinuousCompactSupport₁₀ (u + v)) : compactSupportToL2 μ (u + v) h2 = compactSupportToL2 μ u h + compactSupportToL2 μ v h' := rfl
theorem tL_smul_eq_smul (a : ℂ) (h : IsContinuousCompactSupport₁₀ u) (h2 : IsContinuousCompactSupport₁₀ (a • u)) : compactSupportToL2 μ (a • u) h2 = a • compactSupportToL2 μ u h := rfl
theorem tL_finset_sum {ι : Type} (s : Finset ι) (f : ι → GC N → ℂ) (h : ∀ i, IsContinuousCompactSupport₁₀ (f i)) (h' : IsContinuousCompactSupport₁₀ (∑ i ∈ s, f i)) :
    compactSupportToL2 μ (∑ i ∈ s, f i) h' = ∑ i ∈ s, compactSupportToL2 μ (f i) (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tL_zero_eq_zero μ (by simpa using h')
  | insert x s hx ih =>
    have h3 : IsContinuousCompactSupport₁₀ (∑ i ∈ s, f i) := IsContinuousCompactSupport₁₀.sum s h
    rw [tL_eq_of_eq μ (Finset.sum_insert hx) h' ((h x).add h3), toL2_add μ (h x) h3, ih h3, Finset.sum_insert hx]
theorem rightRegular_toL2 (h : IsContinuousCompactSupport₁₀ u) (g : GC N) : rho μ g (compactSupportToL2 μ u h) = compactSupportToL2 μ _ (h.rt g) := by
  apply Lp.ext
  have a := rI_ae_eq_comp_mul_right μ g (compactSupportToL2 μ u h)
  have b := (mp μ g).quasiMeasurePreserving.ae_eq_comp (tL_ae_eq μ h)
  exact a.trans (b.trans (tL_ae_eq μ (h.rt g)).symm)
theorem inner_toL2₂ (hc : IsContinuousCompactSupport₁₀ c) (hu : IsContinuousCompactSupport₁₀ u) : ⟪compactSupportToL2 μ c hc, compactSupportToL2 μ u hu⟫_ℂ = ∫ y, conj (c y) * u y ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [tL_ae_eq μ hc, tL_ae_eq μ hu] with y e1 e2
  rw [e1, e2]; simp [RCLike.inner_apply, mul_comm]
variable {t : SquareComplexMatrix N → ℂ}
def TestFunctionConvolution₃ (t : SquareComplexMatrix N → ℂ) (u : GC N → ℂ) (y : GC N) : ℂ := ∫ g, t ((LL N).r g) * u (y * g) ∂μ
theorem continuous_testConvolution (ht : IsMatrixTestFunction t) (hu : Continuous u) : Continuous (TestFunctionConvolution₃ μ t u) := by
  have e : TestFunctionConvolution₃ μ t u = fun y => ∫ g in tsupport fun g => t ((LL N).r g), t ((LL N).r g) * u (y * g) ∂μ := funext fun y =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => by
      rw [image_eq_zero_of_notMem_tsupport hg, zero_mul]).symm
  rw [e]
  refine continuous_parametric_integral_of_continuous ?_ ht.2.isCompact
  exact (ht.cont.comp continuous_snd).mul (hu.comp (continuous_fst.mul continuous_snd))
theorem cc_Wc (ht : IsMatrixTestFunction t) (hu : IsContinuousCompactSupport₁₀ u) : IsContinuousCompactSupport₁₀ (TestFunctionConvolution₃ μ t u) := by
  refine ⟨continuous_testConvolution μ ht hu.1, HasCompactSupport.intro (hu.2.isCompact.mul ht.2.isCompact.inv) fun y hy => ?_⟩
  refine integral_eq_zero_of_ae (.of_forall fun g => ?_)
  by_cases e : g ∈ tsupport fun g => t ((LL N).r g)
  · have : y * g ∉ tsupport u := fun e' => hy ⟨y * g, e', g⁻¹, Set.inv_mem_inv.2 e, by simp⟩
    simp [image_eq_zero_of_notMem_tsupport this]
  · have h0 : (fun g : GC N => t ((LL N).r g)) g = 0 := image_eq_zero_of_notMem_tsupport (f := fun g : GC N => t ((LL N).r g)) e
    have : t ((LL N).r g) = 0 := h0
    simp [this]
theorem pair (ht : IsMatrixTestFunction t) (hu : IsContinuousCompactSupport₁₀ u) (hc : IsContinuousCompactSupport₁₀ c) :
    ⟪compactSupportToL2 μ c hc, (testFunctionAction (RR μ) μ t (compactSupportToL2 μ u hu) : Lp ℂ 2 μ)⟫_ℂ = ∫ y, conj (c y) * TestFunctionConvolution₃ μ t u y ∂μ := by
  have hint : Integrable (fun g : GC N => t ((LL N).r g) • rho μ g (compactSupportToL2 μ u hu)) μ := integrable_smul_rep_of_Tt (RR μ) μ ht (compactSupportToL2 μ u hu)
  have e1 : ⟪compactSupportToL2 μ c hc, (testFunctionAction (RR μ) μ t (compactSupportToL2 μ u hu) : Lp ℂ 2 μ)⟫_ℂ =
      ∫ g, ⟪compactSupportToL2 μ c hc, t ((LL N).r g) • rho μ g (compactSupportToL2 μ u hu)⟫_ℂ ∂μ := (integral_inner hint _).symm
  have e2 : ∀ g : GC N, ⟪compactSupportToL2 μ c hc, t ((LL N).r g) • rho μ g (compactSupportToL2 μ u hu)⟫_ℂ =
      ∫ y, t ((LL N).r g) * (conj (c y) * u (y * g)) ∂μ := fun g => by
    rw [inner_smul_right, rightRegular_toL2, inner_toL2₂, integral_const_mul]
  have hI : Integrable (Function.uncurry fun (g y : GC N) => t ((LL N).r g) * (conj (c y) * u (y * g))) (μ.prod μ) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro (ht.2.isCompact.prod hc.2.isCompact) fun p hp => ?_)
    · exact (ht.cont.comp continuous_fst).mul (((Complex.continuous_conj.comp hc.1).comp continuous_snd).mul
        (hu.1.comp (continuous_snd.mul continuous_fst)))
    · by_cases e : p.1 ∈ tsupport fun g => t ((LL N).r g)
      · have : p.2 ∉ tsupport c := fun e' => hp ⟨e, e'⟩
        simp [Function.uncurry, image_eq_zero_of_notMem_tsupport this]
      · have h0 : (fun g : GC N => t ((LL N).r g)) p.1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun g : GC N => t ((LL N).r g)) e
        have : t ((LL N).r p.1) = 0 := h0
        simp [Function.uncurry, this]
  rw [e1]
  simp only [e2]
  rw [integral_integral_swap hI]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show _ = conj (c y) * ∫ g, t ((LL N).r g) * u (y * g) ∂μ
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  show _ * _ = _
  ring
theorem sum_Wc_eq_sum_Wc {ι : Type} [Fintype ι] (a b : ι → SquareComplexMatrix N → ℂ) (ha : ∀ q, IsMatrixTestFunction (a q)) (hb : ∀ q, IsMatrixTestFunction (b q)) (f : ι → GC N → ℂ)
    (hf : ∀ q, IsContinuousCompactSupport₁₀ (f q)) (e : ∑ q, (testFunctionAction (RR μ) μ (a q) (compactSupportToL2 μ (f q) (hf q)) : Lp ℂ 2 μ) = ∑ q, testFunctionAction (RR μ) μ (b q) (compactSupportToL2 μ (f q) (hf q)))
    (y : GC N) : ∑ q, TestFunctionConvolution₃ μ (a q) (f q) y = ∑ q, TestFunctionConvolution₃ μ (b q) (f q) y := by
  have cA : ∀ q, IsContinuousCompactSupport₁₀ (TestFunctionConvolution₃ μ (a q) (f q)) := fun q => cc_Wc μ (ha q) (hf q)
  have cB : ∀ q, IsContinuousCompactSupport₁₀ (TestFunctionConvolution₃ μ (b q) (f q)) := fun q => cc_Wc μ (hb q) (hf q)
  set A : GC N → ℂ := ∑ q, TestFunctionConvolution₃ μ (a q) (f q) with hA
  set B : GC N → ℂ := ∑ q, TestFunctionConvolution₃ μ (b q) (f q) with hB
  have hAc : IsContinuousCompactSupport₁₀ A := IsContinuousCompactSupport₁₀.sum _ cA
  have hBc : IsContinuousCompactSupport₁₀ B := IsContinuousCompactSupport₁₀.sum _ cB
  have hB' : IsContinuousCompactSupport₁₀ ((-1 : ℂ) • B) := IsContinuousCompactSupport₁₀.smul (-1) hBc
  have hc : IsContinuousCompactSupport₁₀ (A + (-1 : ℂ) • B) := hAc.add hB'
  have e0 : compactSupportToL2 μ _ hc = ∑ q, compactSupportToL2 μ _ (cA q) + (-1 : ℂ) • ∑ q, compactSupportToL2 μ _ (cB q) := by
    rw [toL2_add μ hAc hB', tL_smul_eq_smul μ (-1) hBc, tL_finset_sum μ _ _ cA hAc, tL_finset_sum μ _ _ cB hBc]
  have k1 : ∀ (d : ι → SquareComplexMatrix N → ℂ) (hd : ∀ q, IsMatrixTestFunction (d q)) (cD : ∀ q, IsContinuousCompactSupport₁₀ (TestFunctionConvolution₃ μ (d q) (f q))),
      ⟪compactSupportToL2 μ _ hc, ∑ q, compactSupportToL2 μ _ (cD q)⟫_ℂ = ⟪compactSupportToL2 μ _ hc, ∑ q, (testFunctionAction (RR μ) μ (d q) (compactSupportToL2 μ (f q) (hf q)) : Lp ℂ 2 μ)⟫_ℂ := fun d hd cD => by
    have s2 := inner_sum (𝕜 := ℂ) (E := Lp ℂ 2 μ) Finset.univ (fun q => (testFunctionAction (RR μ) μ (d q) (compactSupportToL2 μ (f q) (hf q)) : Lp ℂ 2 μ)) (compactSupportToL2 μ _ hc)
    rw [inner_sum]
    refine Eq.trans ?_ s2.symm
    exact Finset.sum_congr rfl fun q _ => by rw [pair μ (hd q) (hf q) hc, inner_toL2₂]
  have z : ⟪compactSupportToL2 μ _ hc, compactSupportToL2 μ _ hc⟫_ℂ = 0 := by
    nth_rw 2 [e0]
    rw [inner_add_right, inner_smul_right, k1 a ha cA, k1 b hb cB]
    have gen : ∀ X Y : ℂ, X = Y → X + -1 * Y = 0 := fun X Y h => by rw [h]; ring
    exact gen _ _ (congrArg (fun z : Lp ℂ 2 μ => ⟪compactSupportToL2 μ _ hc, z⟫_ℂ) e)
  have z2 : compactSupportToL2 μ _ hc = 0 := inner_self_eq_zero.1 z
  have z3 : (A + (-1 : ℂ) • B) =ᵐ[μ] fun _ => 0 := by
    refine (tL_ae_eq μ hc).symm.trans ?_
    rw [z2]
    exact Lp.coeFn_zero _ _ _
  have z4 := congrFun ((hc.1.ae_eq_iff_eq μ continuous_const).1 z3) y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at z4
  have e1 : A y = ∑ q, TestFunctionConvolution₃ μ (a q) (f q) y := by simp [hA]
  have e2 : B y = ∑ q, TestFunctionConvolution₃ μ (b q) (f q) y := by simp [hB]
  rw [← e1, ← e2]
  linear_combination z4
end UnitaryTraceFormula.RegularRepresentationPairing
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace CommutingOperatorFamily
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.ChainKernelAnalysis
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {π : UnitaryContinuousRep (GC N)}
  (μ : Measure (GC N)) [μ.IsHaarMeasure]

theorem op_sm' {f : GC N → ℂ} (h1 : IsLocallySmooth (SymmetricComplexGL N).toLG fun x => f x⁻¹) (h2 : HasCompactSupport fun x => f x⁻¹)
    (hf : Integrable f μ) (v : π.E) : π.op μ hf v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := by
  have := gc_right μ
  have := SymplecticTransfer.haar_inv_of_right μ
  obtain ⟨t, t1, t2⟩ := IsLocallySmooth.test h1 h2
  have cf : Continuous fun g : GC N => π.ρ g⁻¹ v := (π.cont v).comp continuous_inv
  have e : (fun y => π.ρ y (π.op μ hf v)) = fun y => ∫ g, t ((SymmetricComplexGL N).r (g * y)) • π.ρ g⁻¹ v ∂μ := funext fun y => by
    have e0 : π.op μ hf v = ∫ x, f x • π.ρ x v ∂μ := rfl
    rw [e0, ← π.L_apply, ← (π.L y).integral_comp_comm (π.op_int hf v),
      ← integral_inv_eq_self, ← integral_mul_right_eq_self _ y]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have : t ((SymmetricComplexGL N).r (g * y)) = f (g * y)⁻¹ := (congrFun t2 _).symm
    simp only [this, map_smul, UnitaryContinuousRep.L_apply, ← π.mul]
    simp [_root_.mul_inv_rev]
  show IsLocallySmooth _ _
  rw [e]; exact IsLocallySmooth.locallySmooth_gardingIntegral μ t1 cf

section gel
variable (π)
theorem gel_action_comm (h r : Bool) (k : ℕ) (g : GC N) {v : π.E} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    gelfandInvariant₂ (DLp π) h r k (π.ρ g v) = π.ρ g (gelfandInvariant₂ (DLp π) h r k v) := by
  have e := congrArg Subtype.val (LinearMap.congr_fun (gE_U π h r k g) ⟨v, hv⟩)
  rw [← gE_coe π h r k ⟨v, hv⟩]
  exact (gE_coe π h r k (smoothVectorAction (SymmetricComplexGL N) π g ⟨v, hv⟩)).symm.trans e
theorem gel_mem_Sm (h r : Bool) (k : ℕ) {v : π.E} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) : gelfandInvariant₂ (DLp π) h r k v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := by
  rw [← gE_coe π h r k ⟨v, hv⟩]; exact (gE π h r k ⟨v, hv⟩).2
theorem gelfandInvariant_sum (h r : Bool) (k : ℕ) {ι : Type} (s : Finset ι) (a : ι → π.E) (ha : ∀ i, a i ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    gelfandInvariant₂ (DLp π) h r k (∑ i ∈ s, a i) = ∑ i ∈ s, gelfandInvariant₂ (DLp π) h r k (a i) := by
  have e : ∑ i ∈ s, a i = ((∑ i ∈ s, (⟨a i, ha i⟩ : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π)) : SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π).1 := by
    rw [Submodule.coe_sum]
  rw [e, ← gE_coe, map_sum, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ => gE_coe π h r k _
end gel
theorem gelfandInvariant_integrated_operator {f : GC N → ℂ} (h1 : IsLocallySmooth (SymmetricComplexGL N).toLG fun x => f x⁻¹) (h2 : HasCompactSupport fun x => f x⁻¹)
    (hf : Integrable f μ) (h r : Bool) (k : ℕ) {v : π.E} (hv : v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π) :
    gelfandInvariant₂ (DLp π) h r k (π.op μ hf v) = π.op μ hf (gelfandInvariant₂ (DLp π) h r k v) := by
  have := gc_right μ
  have hs : ∀ u : π.E, π.op μ hf u ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := op_sm' μ h1 h2 hf
  set e := gelfandInvariant₂ (DLp π) h r k (π.op μ hf v) - π.op μ hf (gelfandInvariant₂ (DLp π) h r k v) with he
  have adj : ∀ u ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π, ∀ a ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π, ⟪u, gelfandInvariant₂ (DLp π) h r k a⟫_ℂ =
      (-1 : ℂ) ^ k * ⟪gelfandInvariant₂ (DLp π) (!h) (!r) k u, a⟫_ℂ := fun u hu a ha => by
    have := zAdj (N := N) π (!h) (!r) k u a hu ha
    rw [Bool.not_not, Bool.not_not] at this
    rw [this, ← mul_assoc, ← mul_pow]
    simp
  have key : ∀ u ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π, ⟪u, e⟫_ℂ = 0 := fun u hu => by
    rw [he, inner_sub_right, sub_eq_zero, adj u hu _ (hs v)]
    show (-1 : ℂ) ^ k * ⟪gelfandInvariant₂ (DLp π) (!h) (!r) k u, ∫ x, f x • π.ρ x v ∂μ⟫_ℂ =
      ⟪u, ∫ x, f x • π.ρ x (gelfandInvariant₂ (DLp π) h r k v) ∂μ⟫_ℂ
    rw [← integral_inner (π.op_int hf _), ← integral_inner (π.op_int hf _), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [inner_smul_right]
    rw [← gel_action_comm π h r k x hv, adj u hu _ (rho_mem hv x)]
    ring
  have : e ∈ {u | ⟪u, e⟫_ℂ = 0} := closure_minimal (fun u hu => key u hu.2)
    (isClosed_eq (by fun_prop) continuous_const)
    (mem_closure_smooth_vectors (SymmetricComplexGL N) μ (W := ⊤) ⟨isClosed_univ, fun _ _ _ => trivial⟩ trivial)
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

variable {k b c Q : GC N → CochainMatrix N δ}
theorem ent_inv (hk : Ker w k) (P R) : IsLocallySmooth (SymmetricComplexGL N).toLG fun x => k x⁻¹ P R := by
  have a : IsLocallySmoothRestriction (LL N) fun x => k x⁻¹ P R := (hk.s.inv).comp (enC P R).contDiff
  exact a
theorem ent_cs (hk : Ker w k) (P R) : HasCompactSupport fun x => k x⁻¹ P R := by
  have a : HasCompactSupport fun x => k x⁻¹ := hk.cs.comp_homeomorph (Homeomorph.inv _)
  exact a.comp_left (g := fun M : CochainMatrix N δ => M P R) rfl
theorem kernelOperator_mem_smooth (hk : Ker w k) (c : CH π δ) : opF μ π k c ∈ smD δ π := fun p => by
  rw [← opA_eq_opF π μ hk c, opA_apply_eq_sum]
  exact Submodule.sum_mem _ fun q _ => op_sm' μ (ent_inv hk p q) (ent_cs hk p q) _ _
theorem kernelOperator_comm_central (hk : Ker w k) (h r : Bool) (m : ℕ) {c : CH π δ} (hc : c ∈ smD δ π) :
    opF μ π k (zC π h r m c) = zC π h r m (opF μ π k c) := by
  ext1 p
  rw [← opA_eq_opF π μ hk, ← opA_eq_opF π μ hk]
  show opA π μ hk _ p = gelfandInvariant₂ (DLp π) h r m (opA π μ hk c p)
  rw [opA_apply_eq_sum, opA_apply_eq_sum, gelfandInvariant_sum π h r m _ _ fun q => op_sm' μ (ent_inv hk p q) (ent_cs hk p q) _ _]
  exact Finset.sum_congr rfl fun q _ => (gelfandInvariant_integrated_operator μ (ent_inv hk p q) (ent_cs hk p q) _ h r m (hc q)).symm
theorem kernelOperator_eq_zero_of_orthogonal (hk : Ker w k) {u : CH π δ} (hu : ∀ c ∈ CoK w π, ⟪c, u⟫_ℂ = 0) : opF μ π k u = 0 := by
  refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
  rw [inner_opF_left_eq_inner_opF_kS μ hk, ← inner_conj_symm, hu _ (opF_mem_CoK π μ (Ker_kS hk) _), map_zero]
theorem exists_invariant_kernelOperator_eq (u : CH π δ) : ∃ x ∈ CoK w π, ∀ k : GC N → CochainMatrix N δ, Ker w k → opF μ π k u = opF μ π k x := by
  have : CompleteSpace (CoK w π) := (isClosed_CoK w).completeSpace_coe
  refine ⟨(CoK w π).starProjection u, Submodule.starProjection_apply_mem _ _, fun k hk => ?_⟩
  have h0 : opF μ π k (u - (CoK w π).starProjection u) = 0 :=
    kernelOperator_eq_zero_of_orthogonal μ hk fun c hc => (Submodule.mem_orthogonal _ _).1 (Submodule.sub_starProjection_mem_orthogonal u) c hc
  rw [← opA_eq_opF π μ hk, map_sub, opA_eq_opF, opA_eq_opF, sub_eq_zero] at h0
  exact h0
theorem kernelAdjoint_involutive (k : GC N → CochainMatrix N δ) : kS (kS k) = k := funext fun x => by simp [kS]

theorem comm_of (hQ : Ker w Q) (h : Bool) (m : ℕ)
    (hz : ∀ x ∈ CoK w π, opF μ π b x = zC π h false m (opF μ π Q x)) (hc : Ker w c)
    (hcQ : ∀ x ∈ CoK w π, opF μ π c (opF μ π Q x) = opF μ π Q (opF μ π c x)) {x : CH π δ} (hx : x ∈ CoK w π) :
    opF μ π c (opF μ π b x) = opF μ π b (opF μ π c x) := by
  rw [hz x hx, kernelOperator_comm_central μ hc _ _ _ (kernelOperator_mem_smooth μ hQ x), hcQ x hx, ← hz _ (opF_mem_CoK π μ hc x)]
theorem q_b (hQ : Ker w Q) (hb : Ker w b) (h : Bool) (m : ℕ)
    (hz : ∀ x ∈ CoK w π, opF μ π b x = zC π h false m (opF μ π Q x)) (u : CH π δ) :
    opF μ π Q (opF μ π b u) = opF μ π b (opF μ π Q u) := by
  obtain ⟨x, hx, e⟩ := exists_invariant_kernelOperator_eq (w := w) μ u
  rw [e b hb, e Q hQ]
  exact comm_of μ hQ h m hz hQ (fun _ _ => rfl) hx
theorem kernelOperator_comm_kernelAdjoint (hQ : Ker w Q) (hs : kS Q = Q) (hb : Ker w b) (h : Bool) (m : ℕ)
    (hz : ∀ x ∈ CoK w π, opF μ π b x = zC π h false m (opF μ π Q x)) (u : CH π δ) :
    opF μ π Q (opF μ π (kS b) u) = opF μ π (kS b) (opF μ π Q u) := by
  refine ext_inner_right ℂ fun v => ?_
  have a1 : ∀ y z, ⟪opF μ π Q y, z⟫_ℂ = ⟪y, opF μ π Q z⟫_ℂ := fun y z => by
    have := inner_opF_left_eq_inner_opF_kS μ hQ y z
    rwa [hs] at this
  have a2 : ∀ y z, ⟪opF μ π (kS b) y, z⟫_ℂ = ⟪y, opF μ π b z⟫_ℂ := fun y z => by
    have := inner_opF_left_eq_inner_opF_kS μ (Ker_kS hb) y z
    rwa [kernelAdjoint_involutive] at this
  rw [a1, a2, a2, ← q_b μ hQ hb h m hz v, a1]
end CommutingOperatorFamily
end S
end TwistedTraceFormula
end
end
