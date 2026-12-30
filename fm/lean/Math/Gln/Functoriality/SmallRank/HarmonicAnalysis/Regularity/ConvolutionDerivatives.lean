import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.RegularRepresentationPairing
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.WignerHomotopy
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PointwiseOperators
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.BoundedOperators
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryTraceFormula.RegularRepresentationPairing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.NelsonBound TwistedTraceFormula.CompactAveragingDensity
variable {N : ℕ} (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem der_f {a : SquareComplexMatrix N → ℂ} (ha : IsMatrixTestFunction a) (X : (LL N).g) {φ : GC N → ℂ} (hφ : Continuous φ) (t : ℝ) :
    HasDerivAt (fun s => ∫ g, a ((LL N).r ((LL N).ex X s * g)) * φ g ∂μ)
      (∫ g, (LL N).dv X 0 a ((LL N).r ((LL N).ex X t * g)) * φ g ∂μ) t := by
  have hd : ∀ g s, HasDerivAt (fun t => a ((LL N).r ((LL N).ex X t * g))) ((LL N).dv X 0 a ((LL N).r ((LL N).ex X s * g))) s :=
    fun g s => by simpa [LG.ex_z] using ha.hd X 0 g s
  obtain ⟨M, hM⟩ := (ha.dv X 0).cont.bounded_above_of_compact_support (ha.dv X 0).2
  have hC := ((isCompact_closedBall t 1).image ((LL N).ex_cont X)).inv.mul ha.2
  set C := ((LL N).ex X '' Metric.closedBall t 1)⁻¹ * tsupport (fun g => a ((LL N).r g))
  obtain ⟨P, hP⟩ := hC.exists_bound_of_continuousOn hφ.continuousOn
  have c : ∀ {b : SquareComplexMatrix N → ℂ}, IsMatrixTestFunction b → ∀ s, Continuous fun g => b ((LL N).r ((LL N).ex X s * g)) * φ g := fun hb s =>
    (hb.cont.comp (by fun_prop)).mul hφ
  have mC : ∀ s ∈ Metric.ball t 1, ∀ g ∉ C, (LL N).ex X s * g ∉ tsupport fun g => a ((LL N).r g) := fun s hs g hg e =>
    hg ⟨((LL N).ex X s)⁻¹, inv_mem_inv.2 ⟨s, Metric.ball_subset_closedBall hs, rfl⟩, _, e, by simp⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun s => (c ha s).aestronglyMeasurable) ((c ha t).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hC fun g hg => ?_)) (c (ha.dv X 0) t).aestronglyMeasurable
    (bound := C.indicator fun _ => M * P) (.of_forall fun g s hs => ?_)
    ((integrable_indicator_iff hC.measurableSet).2 (integrableOn_const hC.measure_lt_top.ne))
    (.of_forall fun g s _ => (hd g s).mul_const _)).2
  · have h0 : (fun g : GC N => a ((LL N).r g)) ((LL N).ex X t * g) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun g : GC N => a ((LL N).r g)) (mC t (Metric.mem_ball_self one_pos) g hg)
    have : a ((LL N).r ((LL N).ex X t * g)) = 0 := h0
    rw [this, zero_mul]
  · by_cases e : g ∈ C
    · rw [indicator_of_mem e, norm_mul]
      exact mul_le_mul (hM _) (hP _ e) (norm_nonneg _) ((norm_nonneg _).trans (hM 1))
    · rw [indicator_of_notMem e, ha.supp X 0 (mC s hs g e)]; simp
variable {t t' : SquareComplexMatrix N → ℂ} {f : GC N → ℂ}
theorem hasDer (ht : IsMatrixTestFunction t) (hf : Continuous f) (Z : SquareComplexMatrix N) (y : GC N) :
    HasDerivAt (fun s : ℝ => TestFunctionConvolution₃ μ t f (y * AutomorphicRepresentationsGL.matrixExpGL Z s)) (TestFunctionConvolution₃ μ (NegLeftDeriv₂ Z t) f y) 0 := by
  set Z' : (LL N).g := ⟨Z, Submodule.mem_top⟩ with hZ
  have h1 := der_f μ ht Z' (φ := fun g => f (y * g)) (hf.comp (by fun_prop)) 0
  simp only [LG.ex_zero, one_mul] at h1
  have h1' : HasDerivAt (fun s => ∫ g, t ((LL N).r ((LL N).ex Z' s * g)) * f (y * g) ∂μ)
      (∫ g, (LL N).dv Z' 0 t ((LL N).r g) * f (y * g) ∂μ) (-(0 : ℝ)) := by simpa using h1
  have h2 := h1'.scomp (0 : ℝ) (hasDerivAt_neg 0)
  have e : (fun s : ℝ => TestFunctionConvolution₃ μ t f (y * AutomorphicRepresentationsGL.matrixExpGL Z s)) =
      (fun s => ∫ g, t ((LL N).r ((LL N).ex Z' s * g)) * f (y * g) ∂μ) ∘ Neg.neg := funext fun s => by
    show ∫ g, t ((LL N).r g) * f (y * AutomorphicRepresentationsGL.matrixExpGL Z s * g) ∂μ = ∫ g, t ((LL N).r ((LL N).ex Z' (-s) * g)) * f (y * g) ∂μ
    rw [← integral_mul_left_eq_self (fun g => t ((LL N).r ((LL N).ex Z' (-s) * g)) * f (y * g)) ((LL N).ex Z' s)]
    refine integral_congr_ae (.of_forall fun g => ?_)
    have : (LL N).ex Z' (-s) * ((LL N).ex Z' s * g) = g := by
      rw [← mul_assoc, ← LG.ex_add]; simp [LG.ex_zero]
    have e2 : (LL N).ex Z' s = AutomorphicRepresentationsGL.matrixExpGL Z s := rfl
    beta_reduce
    rw [this, e2, mul_assoc]
  rw [e]
  refine h2.congr_deriv ?_
  show _ = ∫ g, NegLeftDeriv₂ Z t ((LL N).r g) * f (y * g) ∂μ
  simp only [NegLeftDeriv₂, neg_mul, integral_neg]
  simp
  rfl
theorem integrable_testConvolution_integrand (ht : IsMatrixTestFunction t) (hf : Continuous f) (y : GC N) : Integrable (fun g => t ((LL N).r g) * f (y * g)) μ :=
  int_t μ ht (hf.comp (by fun_prop : Continuous fun g : GC N => y * g))
theorem testConvolution_add (ht : IsMatrixTestFunction t) (ht' : IsMatrixTestFunction t') (hf : Continuous f) : TestFunctionConvolution₃ μ (t + t') f = TestFunctionConvolution₃ μ t f + TestFunctionConvolution₃ μ t' f := funext fun y => by
  show ∫ g, (t + t') ((LL N).r g) * f (y * g) ∂μ = ∫ g, t ((LL N).r g) * f (y * g) ∂μ + ∫ g, t' ((LL N).r g) * f (y * g) ∂μ
  rw [← integral_add (integrable_testConvolution_integrand μ ht hf y) (integrable_testConvolution_integrand μ ht' hf y)]
  simp only [Pi.add_apply, add_mul]
theorem testConvolution_smul (a : ℂ) : TestFunctionConvolution₃ μ (a • t) f = a • TestFunctionConvolution₃ μ t f := funext fun y => by
  show ∫ g, (a • t) ((LL N).r g) * f (y * g) ∂μ = a * ∫ g, t ((LL N).r g) * f (y * g) ∂μ
  rw [← integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
variable (N) in
def TestFunctionSubmodule₂ : Submodule ℂ (SquareComplexMatrix N → ℂ) where
  carrier := {t | IsMatrixTestFunction t}
  add_mem' h h' := IsMatrixTestFunction.add h h'
  zero_mem' := IsMatrixTestFunction.zero
  smul_mem' c _ h := IsMatrixTestFunction.smul c h
theorem testFunction_deriv_add (ht : IsMatrixTestFunction t) (ht' : IsMatrixTestFunction t') (Z : SquareComplexMatrix N) : NegLeftDeriv₂ Z (t + t') = NegLeftDeriv₂ Z t + NegLeftDeriv₂ Z t' := funext fun M => by
  have d1 := ht.1.differentiable (by simp) M
  have d2 := ht'.1.differentiable (by simp) M
  simp only [NegLeftDeriv₂, LG.dv, Pi.add_apply]
  rw [show t + t' = fun M => t M + t' M from rfl, fderiv_fun_add d1 d2]
  simp [neg_add]
  ring
theorem Dm_map_smul (ht : IsMatrixTestFunction t) (a : ℂ) (Z : SquareComplexMatrix N) : NegLeftDeriv₂ Z (a • t) = a • NegLeftDeriv₂ Z t := funext fun M => by
  have d1 := ht.1.differentiable (by simp) M
  simp only [NegLeftDeriv₂, LG.dv, Pi.smul_apply]
  rw [show a • t = fun M => a • t M from rfl, fderiv_fun_const_smul d1]
  simp
def TestFunctionDerivative (Z : SquareComplexMatrix N) (v : TestFunctionSubmodule₂ N) : TestFunctionSubmodule₂ N := ⟨NegLeftDeriv₂ Z v.1, Tt_Dm Z v.2⟩
theorem Dc_map_add (Z : SquareComplexMatrix N) (v w : TestFunctionSubmodule₂ N) : TestFunctionDerivative Z (v + w) = TestFunctionDerivative Z v + TestFunctionDerivative Z w := Subtype.ext (testFunction_deriv_add v.2 w.2 Z)
theorem Dc_map_smul (Z : SquareComplexMatrix N) (a : ℂ) (v : TestFunctionSubmodule₂ N) : TestFunctionDerivative Z (a • v) = a • TestFunctionDerivative Z v := Subtype.ext (Dm_map_smul v.2 a Z)
def DerivativeOperatorMatrix (h : Bool) : Matrix (Fin N) (Fin N) (Module.End ℂ (TestFunctionSubmodule₂ N)) := fun a b =>
  { toFun := hp TestFunctionDerivative h a b
    map_add' := fun v w => by simp only [hp, Dc_map_add]; module
    map_smul' := fun c v => by simp only [hp, Dc_map_smul, RingHom.id_apply]; module }
variable {ι : Type} [Fintype ι] (F : ι → GC N → ℂ) (hF : ∀ q, Continuous (F q))
def ConvolutionSumMap : (ι → TestFunctionSubmodule₂ N) →ₗ[ℂ] (GC N → ℂ) where
  toFun T y := ∑ q, TestFunctionConvolution₃ μ (T q).1 (F q) y
  map_add' T T' := funext fun y => by
    simp only [Pi.add_apply, Submodule.coe_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => congrFun (testConvolution_add μ (T q).2 (T' q).2 (hF q)) y
  map_smul' c T := funext fun y => by
    simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => congrFun (testConvolution_smul μ c) y
theorem lie_W (T : ι → TestFunctionSubmodule₂ N) (Z : SquareComplexMatrix N) :
    AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id (GC N)) Z (ConvolutionSumMap μ F hF T) = ConvolutionSumMap μ F hF fun q => TestFunctionDerivative Z (T q) := funext fun y =>
  (HasDerivAt.fun_sum fun q _ => hasDer μ (T q).2 (hF q) Z y).deriv
theorem eH_WL_eq_WL_Mh (h : Bool) (a b : Fin N) (T : ι → TestFunctionSubmodule₂ N) :
    S.eH (if h then -Complex.I else Complex.I) (MonoidHom.id (GC N)) a b (ConvolutionSumMap μ F hF T) = ConvolutionSumMap μ F hF fun q => DerivativeOperatorMatrix h a b (T q) := by
  have e : (fun q => DerivativeOperatorMatrix h a b (T q)) = (1 / 2 : ℂ) • ((fun q => TestFunctionDerivative (Eab a b) (T q)) +
      (if h then -Complex.I else Complex.I) • fun q => TestFunctionDerivative (Complex.I • Eab a b) (T q)) := rfl
  rw [e, map_smul, map_add, map_smul, ← lie_W, ← lie_W]
  rfl
theorem pw_eH_WL_eq_WL_Mh_pow (h : Bool) (m : ℕ) (a b : Fin N) (T : ι → TestFunctionSubmodule₂ N) :
    S.pw (S.eH (if h then -Complex.I else Complex.I) (MonoidHom.id (GC N))) m a b (ConvolutionSumMap μ F hF T) =
      ConvolutionSumMap μ F hF fun q => ((DerivativeOperatorMatrix h ^ m) a b) (T q) := by
  induction m generalizing a b T with
  | zero =>
    by_cases e : a = b
    · subst e; simp [S.pw]
    · have : (fun q => ((DerivativeOperatorMatrix h ^ 0) a b) (T q)) = 0 := funext fun q => by simp [Matrix.one_apply, e]
      rw [this, map_zero]; simp [S.pw, e]
  | succ m ih =>
    simp only [S.pw, ih, eH_WL_eq_WL_Mh]
    rw [← map_sum]
    congr 1
    funext q
    simp only [pow_succ', Matrix.mul_apply, LinearMap.sum_apply, Module.End.mul_apply, Finset.sum_apply]
theorem fold_c (h : Bool) (l : List (Fin N × Fin N)) (v : TestFunctionSubmodule₂ N) :
    (l.foldr (fun p u => hp TestFunctionDerivative h p.1 p.2 u) v).1 = l.foldr (fun p u => hp NegLeftDeriv₂ h p.1 p.2 u) v.1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.foldr_cons]
    rw [← ih]
    rfl
theorem coe_gelfand_testFunctionDerivative (h : Bool) (k : ℕ) (v : TestFunctionSubmodule₂ N) : (gelfandInvariant₂ TestFunctionDerivative h false k v).1 = gT h false k v.1 := by
  simp only [gelfandInvariant₂, gT, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun i _ => fold_c h _ v
theorem gelfandTrace_convolution (h : Bool) (k : ℕ) (hk : k ≠ 0) (T : ι → TestFunctionSubmodule₂ N) :
    S.gelfandInvariantTrace (S.eH (if h then -Complex.I else Complex.I) (MonoidHom.id (GC N))) k (ConvolutionSumMap μ F hF T) =
      ConvolutionSumMap μ F hF fun q => gelfandInvariant₂ TestFunctionDerivative h false k (T q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  simp only [S.gelfandInvariantTrace, pw_eH_WL_eq_WL_Mh_pow]
  rw [← map_sum]
  congr 1
  funext q
  rw [(gelfandInvariant_eq_trace_pow TestFunctionDerivative h (DerivativeOperatorMatrix h) (fun _ _ _ => rfl) n (T q)).1]
  simp [Matrix.trace, Matrix.diag, LinearMap.sum_apply]
end UnitaryTraceFormula.RegularRepresentationPairing
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace ComplexConjugate ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryTraceFormula.RegularRepresentationPairing
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.NelsonBound TwistedTraceFormula.CompactAveragingDensity
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ)
theorem cut (C : Set (GC N)) (hC : IsCompact C) : ∃ ψ : GC N → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧
    (∀ g ∈ (SymmetricComplexGL N).K, ∀ y, ψ (y * g) = ψ y) ∧ ∀ y ∈ C, ψ y = 1 := by
  obtain ⟨φ, h1, -, h3, h4⟩ := exists_continuous_one_zero_of_isCompact (X := GC N) hC isClosed_empty (by simp)
  have hK : IsCompact ((SymmetricComplexGL N).K : Set (GC N)) := (SymmetricComplexGL N).cpt
  have hne : ((SymmetricComplexGL N).K : Set (GC N)).Nonempty := ⟨1, one_mem _⟩
  refine ⟨fun y => sSup ((fun k => φ (y * k)) '' ((SymmetricComplexGL N).K : Set (GC N))), ?_, ?_, ?_, ?_⟩
  · exact hK.continuous_sSup (f := fun y k => φ (y * k)) (φ.continuous.comp (by fun_prop))
  · refine HasCompactSupport.intro (h3.isCompact.mul hK.inv) fun y hy => ?_
    have hs : (fun k => φ (y * k)) '' ((SymmetricComplexGL N).K : Set (GC N)) ⊆ {0} := by
      rintro _ ⟨k, hk, rfl⟩
      have : y * k ∉ tsupport φ := fun e => hy ⟨y * k, e, k⁻¹, inv_mem_inv.2 hk, by simp⟩
      exact image_eq_zero_of_notMem_tsupport this
    show sSup _ = 0
    rw [(hne.image _).subset_singleton_iff.1 hs, csSup_singleton]
  · intro g hg y
    have : (fun k => φ (y * g * k)) '' ((SymmetricComplexGL N).K : Set (GC N)) = (fun k => φ (y * k)) '' ((SymmetricComplexGL N).K : Set (GC N)) := by
      ext z
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨g * k, mul_mem hg hk, by simp [mul_assoc]⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨g⁻¹ * k, mul_mem (inv_mem hg) hk, by simp [mul_assoc]⟩
    simp only [this]
  · intro y hy
    refine le_antisymm (csSup_le (hne.image _) ?_) (le_csSup ?_ ⟨1, one_mem _, ?_⟩)
    · rintro _ ⟨k, -, rfl⟩; exact (h4 _).2
    · exact ⟨1, by rintro _ ⟨k, -, rfl⟩; exact (h4 _).2⟩
    · simpa using h1 hy
variable {w}
theorem ker_test {k : GC N → CochainMatrix N δ} (h : Ker w k) (p q : CochainIndex N δ) : ∃ T : SquareComplexMatrix N → ℂ, IsMatrixTestFunction T ∧ ∀ x, k x p q = T ((LL N).r x) := by
  obtain ⟨T, t1, t2⟩ := IsLocallySmooth.test (L := LL N) (f := fun x => k x p q) (fun x => h.sm p q x)
    (h.cs.comp_left (g := fun M : CochainMatrix N δ => M p q) rfl)
  exact ⟨T, t1, fun x => congrFun t2 x⟩
variable (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem kernelOperator_apply_eq_sum (π : UnitaryContinuousRep (GC N)) (k : GC N → CochainMatrix N δ) (T : CochainIndex N δ → CochainIndex N δ → SquareComplexMatrix N → ℂ) (hT : ∀ p q, IsMatrixTestFunction (T p q))
    (e : ∀ p q x, k x p q = T p q ((LL N).r x)) (c : CH π δ) (p : CochainIndex N δ) :
    (opF μ π k c).ofLp p = ∑ q, testFunctionAction π μ (T p q) (c.ofLp q) := by
  show ∫ x, ∑ q, k x p q • π.ρ x (c.ofLp q) ∂μ = _
  simp only [e]
  rw [integral_finsetSum _ fun q _ => integrable_smul_rep_of_Tt π μ (hT p q) (c.ofLp q)]
  rfl
theorem oT_mem_Sm (π : UnitaryContinuousRep (GC N)) {t : SquareComplexMatrix N → ℂ} (ht : IsMatrixTestFunction t) (v : π.E) : testFunctionAction π μ t v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := by
  have s : IsLocallySmoothRestriction (LL N) fun x => t ((LL N).r x) := fun x => ⟨t, ht.1, .of_forall fun _ => rfl⟩
  exact TwistedTraceFormula.S.CommutingOperatorFamily.op_sm' μ (f := fun x => t ((LL N).r x)) s.inv (ht.2.comp_homeomorph (Homeomorph.inv _))
    (ht.cont.integrable_of_hasCompactSupport ht.2) v
theorem conv_eq {k : GC N → CochainMatrix N δ} {T : CochainIndex N δ → CochainIndex N δ → SquareComplexMatrix N → ℂ} (hT : ∀ p q, IsMatrixTestFunction (T p q))
    (e : ∀ p q x, k x p q = T p q ((LL N).r x)) {f : GC N → CochainIndex N δ → ℂ} (hf : ∀ q, Continuous fun y => f y q) (p : CochainIndex N δ) (y : GC N) :
    ∫ x, ∑ q, k x p q * f (y * x) q ∂μ = ∑ q, TestFunctionConvolution₃ μ (T p q) (fun y' => f y' q) y := by
  simp only [e]
  rw [integral_finsetSum _ fun q _ => integrable_testConvolution_integrand μ (hT p q) (hf q) y]
  rfl
theorem Wc_eq_of_eqOn_tsupport {t : SquareComplexMatrix N → ℂ} (u v : GC N → ℂ) (y : GC N)
    (h : ∀ g ∈ tsupport (fun g => t ((LL N).r g)), u (y * g) = v (y * g)) : TestFunctionConvolution₃ μ t u y = TestFunctionConvolution₃ μ t v y := by
  refine integral_congr_ae (.of_forall fun g => ?_)
  by_cases e : g ∈ tsupport fun g => t ((LL N).r g)
  · beta_reduce; rw [h g e]
  · have h0 : (fun g : GC N => t ((LL N).r g)) g = 0 := image_eq_zero_of_notMem_tsupport (f := fun g : GC N => t ((LL N).r g)) e
    have : t ((LL N).r g) = 0 := h0
    beta_reduce; rw [this, zero_mul, zero_mul]
theorem gelLoc_aux (Qk zk : GC N → CochainMatrix N δ) (hQ : Ker w Qk) (hz : Ker w zk) (h : Bool) (k : ℕ) (hk : k ≠ 0)
    (H : ∀ (π : UnitaryContinuousRep (GC N)) (x : CH π δ), x ∈ CoK w π → opF μ π zk x = zC π h false k (opF μ π Qk x))
    (f : GC N → CochainIndex N δ → ℂ) (hfc : ∀ q, Continuous fun y => f y q)
    (hfK : ∀ g ∈ (SymmetricComplexGL N).K, ∀ y p, ∑ q, kA w g p q * f (y * g) q = f y p) (y : GC N) (p : CochainIndex N δ) :
    ∫ x, ∑ q, zk x p q * f (y * x) q ∂μ =
      S.gelfandInvariantTrace (S.eH (if h then -Complex.I else Complex.I) (MonoidHom.id (GC N))) k
        (fun y' => ∫ x, ∑ q, Qk x p q * f (y' * x) q ∂μ) y := by
  choose TQ hTQ eQ using ker_test hQ
  choose Tz hTz eZ using ker_test hz
  have hG : ∀ p q, IsMatrixTestFunction (gT h false k (TQ p q)) := fun p q => isMatrixTestFunction_gT h false k (hTQ p q)
  have cmp : ∀ {t : SquareComplexMatrix N → ℂ}, IsMatrixTestFunction t → IsCompact (tsupport fun g => t ((LL N).r g)) := fun ht => ht.2
  set C0 : Set (GC N) := ⋃ q, (tsupport (fun g => Tz p q ((LL N).r g)) ∪ tsupport (fun g => gT h false k (TQ p q) ((LL N).r g))) with hC0
  have hC : IsCompact ((fun g => y * g) '' C0) :=
    (isCompact_iUnion fun q => (cmp (hTz p q)).union (cmp (hG p q))).image (by fun_prop)
  obtain ⟨ψ, c1, c2, c3, c4⟩ := cut _ hC
  set u : CochainIndex N δ → GC N → ℂ := fun q y' => (ψ y' : ℂ) * f y' q with hu
  have cu : ∀ q, IsContinuousCompactSupport₁₀ (u q) := fun q => ⟨(Complex.continuous_ofReal.comp c1).mul (hfc q),
    HasCompactSupport.mul_right (c2.comp_left (g := Complex.ofReal) rfl)⟩
  set x : CH (RR μ) δ := WithLp.toLp 2 fun q => compactSupportToL2 μ (u q) (cu q) with hx
  have xq : ∀ q, x.ofLp q = compactSupportToL2 μ (u q) (cu q) := fun q => rfl
  have hxK : x ∈ CoK w (RR μ) := by
    intro g hg p'
    show ∑ q, kA w g p' q • rho μ g (compactSupportToL2 μ (u q) (cu q)) = compactSupportToL2 μ (u p') (cu p')
    simp only [rightRegular_toL2]
    have hs : ∀ q, IsContinuousCompactSupport₁₀ (kA w g p' q • fun y' => u q (y' * g)) := fun q => IsContinuousCompactSupport₁₀.smul _ ((cu q).rt g)
    calc ∑ q, kA w g p' q • compactSupportToL2 μ _ ((cu q).rt g) = ∑ q, compactSupportToL2 μ _ (hs q) :=
          Finset.sum_congr rfl fun q _ => (tL_smul_eq_smul μ _ ((cu q).rt g) (hs q)).symm
      _ = compactSupportToL2 μ _ (IsContinuousCompactSupport₁₀.sum _ hs) := (tL_finset_sum μ _ _ hs _).symm
      _ = compactSupportToL2 μ (u p') (cu p') := tL_eq_of_eq μ (funext fun y' => by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hu, c3 g hg y']
        rw [← hfK g hg y' p', Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring) _ _
  have e0 : (opF μ (RR μ) zk x).ofLp p = gelfandInvariant₂ (DLp (RR μ)) h false k ((opF μ (RR μ) Qk x).ofLp p) :=
    congrArg (fun c : CH (RR μ) δ => c.ofLp p) (H _ x hxK)
  rw [kernelOperator_apply_eq_sum μ _ zk Tz hTz eZ, kernelOperator_apply_eq_sum μ _ Qk TQ hTQ eQ,
    TwistedTraceFormula.S.CommutingOperatorFamily.gelfandInvariant_sum _ _ _ _ _ _ fun q => oT_mem_Sm μ _ (hTQ p q) _] at e0
  simp only [gelfandInvariant_oT (RR μ) μ h false k (hTQ p _)] at e0
  have e1 := sum_Wc_eq_sum_Wc μ (Tz p) (fun q => gT h false k (TQ p q)) (hTz p) (hG p) u cu e0 y
  have v1 : ∀ {t : SquareComplexMatrix N → ℂ} (q : CochainIndex N δ), (tsupport (fun g => t ((LL N).r g)) ⊆ C0) →
      TestFunctionConvolution₃ μ t (u q) y = TestFunctionConvolution₃ μ t (fun y' => f y' q) y := fun q hs => Wc_eq_of_eqOn_tsupport μ _ _ y fun g hg => by
    have : ψ (y * g) = 1 := c4 _ ⟨g, hs hg, rfl⟩
    simp [hu, this]
  rw [conv_eq μ hTz eZ hfc p y]
  have hF : (fun y' => ∫ x, ∑ q, Qk x p q * f (y' * x) q ∂μ) =
      ConvolutionSumMap μ (fun q y' => f y' q) hfc (fun q => ⟨TQ p q, hTQ p q⟩) := funext fun y' => conv_eq μ hTQ eQ hfc p y'
  rw [hF, gelfandTrace_convolution μ _ hfc h k hk]
  show _ = ∑ q, TestFunctionConvolution₃ μ (gelfandInvariant₂ TestFunctionDerivative h false k ⟨TQ p q, hTQ p q⟩).1 (fun y' => f y' q) y
  simp only [coe_gelfand_testFunctionDerivative]
  calc _ = ∑ q, TestFunctionConvolution₃ μ (Tz p q) (u q) y := Finset.sum_congr rfl fun q _ => (v1 q fun g hg =>
        Set.mem_iUnion.2 ⟨q, Or.inl hg⟩).symm
    _ = ∑ q, TestFunctionConvolution₃ μ (gT h false k (TQ p q)) (u q) y := e1
    _ = _ := Finset.sum_congr rfl fun q _ => v1 q fun g hg => Set.mem_iUnion.2 ⟨q, Or.inr hg⟩
end UnitaryTraceFormula.RegularRepresentationPairing
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.RegularRepresentationPairing
section pull
variable {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) ℂ →* H) (s : ℂ)
theorem lie_pull (X : Matrix (Fin n) (Fin n) ℂ) (Ψ : H → ℂ) (x : H) :
    AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X (fun y => Ψ (x * j y)) = fun y => AutomorphicRepresentationsGL.lieDerivativeAlong j X Ψ (x * j y) := funext fun y => by
  simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, map_mul, MonoidHom.id_apply, mul_assoc]
theorem eH_comp_mul_pullback (a b : Fin n) (Ψ : H → ℂ) (x : H) :
    TwistedTraceFormula.S.eH s (MonoidHom.id _) a b (fun y => Ψ (x * j y)) = fun y => TwistedTraceFormula.S.eH s j a b Ψ (x * j y) := funext fun y => by
  simp only [TwistedTraceFormula.S.eH, lie_pull, Pi.smul_apply, Pi.add_apply]
theorem pw_eH_comp_mul_pullback (m : ℕ) (a b : Fin n) (Ψ : H → ℂ) (x : H) :
    TwistedTraceFormula.S.pw (TwistedTraceFormula.S.eH s (MonoidHom.id _)) m a b (fun y => Ψ (x * j y)) =
      fun y => TwistedTraceFormula.S.pw (TwistedTraceFormula.S.eH s j) m a b Ψ (x * j y) := by
  induction m generalizing a b with
  | zero => by_cases e : a = b <;> simp [TwistedTraceFormula.S.pw, e]; rfl
  | succ m ih =>
    funext y
    simp only [TwistedTraceFormula.S.pw, ih, eH_comp_mul_pullback, Finset.sum_apply]
theorem gelfandTrace_pullback (m : ℕ) (Ψ : H → ℂ) (x : H) :
    TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH s (MonoidHom.id _)) m (fun y => Ψ (x * j y)) = fun y => TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH s j) m Ψ (x * j y) := by
  funext y
  simp only [TwistedTraceFormula.S.gelfandInvariantTrace, pw_eH_comp_mul_pullback, Finset.sum_apply]
theorem lie_smul (X : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (F : H → ℂ) : AutomorphicRepresentationsGL.lieDerivativeAlong j X (c • F) = c • AutomorphicRepresentationsGL.lieDerivativeAlong j X F := funext fun y => by
  simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, Pi.smul_apply, smul_eq_mul]
  exact deriv_const_mul_field c
theorem eH_map_smul (a b : Fin n) (c : ℂ) (F : H → ℂ) : TwistedTraceFormula.S.eH s j a b (c • F) = c • TwistedTraceFormula.S.eH s j a b F := by
  simp only [TwistedTraceFormula.S.eH, lie_smul]
  module
theorem operatorMatrixPow_smul (m : ℕ) (a b : Fin n) (c : ℂ) (F : H → ℂ) :
    TwistedTraceFormula.S.pw (TwistedTraceFormula.S.eH s j) m a b (c • F) = c • TwistedTraceFormula.S.pw (TwistedTraceFormula.S.eH s j) m a b F := by
  induction m generalizing a b with
  | zero => by_cases e : a = b <;> simp [TwistedTraceFormula.S.pw, e]
  | succ m ih => simp only [TwistedTraceFormula.S.pw, ih, eH_map_smul, Finset.smul_sum]
theorem gelfandTrace_smul (m : ℕ) (c : ℂ) (F : H → ℂ) : TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH s j) m (c • F) = c • TwistedTraceFormula.S.gelfandInvariantTrace (TwistedTraceFormula.S.eH s j) m F := by
  simp only [TwistedTraceFormula.S.gelfandInvariantTrace, operatorMatrixPow_smul, Finset.smul_sum]
end pull
end UnitaryTraceFormula.RegularRepresentationPairing
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
theorem S.gelLoc : S.PointwiseGelfandIdentity := fun N δ _ _ w μ hμ Qk zk hQ hz h k hk H f hfc hfK y p => by
  have := hμ
  have := BumpSmoothing.gc_right μ
  exact UnitaryTraceFormula.RegularRepresentationPairing.gelLoc_aux μ Qk zk hQ hz h k hk H f hfc hfK y p
theorem S.regG : S.EigencochainGelfandInvariants := fun E _ _ n d l J V μ Q zQ x' G hy rv hx p i h k hk => by
  obtain ⟨qK, -, qz, qH⟩ := hy.qz
  funext a
  set f : GC (n + 1) → CochainIndex (n + 1) (Fin (l.d i) × Fin (l.d i)) → ℂ := fun y q => G (a * jP d i y) (Function.update p i q) with hf
  have hfc : ∀ q, Continuous fun y => f y q := fun q =>
    (rv.cont (Function.update p i q)).comp (continuous_const.mul (continuous_jP d i))
  have hfK : ∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ y p', ∑ q, kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g p' q * f (y * g) q = f y p' := fun g hg y p' => by
    have := rv.coK i g hg (a * jP d i y) (Function.update p i p')
    simpa [hf, mul_assoc, map_mul] using this
  have hk' : (k : ℕ) ≠ 0 := fun e => hk (Fin.ext e)
  have gl := S.gelLoc (n + 1) _ (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hy.haar (Q i) (zQ i h k) (qK i) (qz i h k) h k hk'
    (fun π x hx => qH i π x hx h k) f hfc hfK 1 (p i)
  have e1 : ∀ y', (∫ x, ∑ q, Q i x (p i) q * f (y' * x) q ∂μ) = (x' (Sum.inr (Sum.inl i)) • fun y => G (a * jP d i y) p) y' := fun y' => by
    have := rv.eig (Sum.inr (Sum.inl i)) (a * jP d i y') p
    simpa [S.PointwiseOperatorFamily, S.placeKernelPointwise, hf, mul_assoc, map_mul] using this
  have e2 : (∫ x, ∑ q, zQ i h k x (p i) q * f (1 * x) q ∂μ) = x' (Sum.inr (Sum.inr (i, h, k))) * G a p := by
    have := rv.eig (Sum.inr (Sum.inr (i, h, k))) a p
    simpa [S.PointwiseOperatorFamily, S.placeKernelPointwise, hf] using this
  rw [e2, funext e1, UnitaryTraceFormula.RegularRepresentationPairing.gelfandTrace_smul, UnitaryTraceFormula.RegularRepresentationPairing.gelfandTrace_pullback (jP d i) _ _ (fun b => G b p) a] at gl
  simp only [Pi.smul_apply, smul_eq_mul, map_one, mul_one] at gl ⊢
  have h0 := hx i
  rw [div_mul_eq_mul_div, gl, mul_div_cancel_left₀ _ h0]
end TwistedTraceFormula
end
end
