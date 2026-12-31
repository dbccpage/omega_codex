import Gln.Functoriality.TensorProducts.JacquetIntegral.LimitsAlongLine
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.PolynomialBounds
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.E
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily C
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {c : Par K m} {f u : ArchimedeanGL₃ K m → ℂ}
  {ν : Measure (ArchimedeanGL₃ K m)} [ν.IsHaarMeasure] {a φ φ' : ArchimedeanMatrixAlgebra₂ K m → ℂ} {ι : Type} [Fintype ι] {M : ArchimedeanGL₃ K m → ι → ι → ℂ} {h : ι → ArchimedeanGL₃ K m → ℂ}
theorem rightConvolutionAction_mul_of_conj {κ : ArchimedeanGL₃ K m} (H : ∀ x : ArchimedeanGL₃ K m, φ (rI (κ⁻¹ * x * κ)) = φ' (rI x)) (g : ArchimedeanGL₃ K m) :
    RightConvolutionAction₂ ν φ u (g * κ) = RightConvolutionAction₂ ν φ' (fun y => u (y * κ)) g := by
  have := CyclicBaseChange.I.OnePlacePolynomialBounds.haar_rightI ν
  show ∫ x, φ (rI x) * u (g * κ * x) ∂ν = ∫ x, φ' (rI x) * u (g * x * κ) ∂ν
  rw [← integral_mul_left_eq_self _ κ⁻¹, ← integral_mul_right_eq_self _ κ]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show φ (rI (κ⁻¹ * (x * κ))) * u (g * κ * (κ⁻¹ * (x * κ))) = φ' (rI x) * u (g * x * κ)
  rw [← H x]
  simp only [mul_assoc, mul_inv_cancel_left]
theorem integrable_test_mul_translate₂ (t : (LL K m).Test φ) (hu : Continuous u) (g : ArchimedeanGL₃ K m) : Integrable (fun x => φ (rI x) * u (g * x)) ν :=
  (t.cont.mul (hu.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport t.2.mul_right
theorem rightConvolutionAction_sum (t : (LL K m).Test φ) (hc : ∀ i, Continuous (h i)) (z : ι → ℂ) (g : ArchimedeanGL₃ K m) :
    RightConvolutionAction₂ ν φ (fun y => ∑ i, z i * h i y) g = ∑ i, z i * RightConvolutionAction₂ ν φ (h i) g := by
  simp only [RightConvolution₃, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (integrable_test_mul_translate₂ t (hc i) g).const_mul _]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem rightConvolutionAction_deriv_eq_sum (t : (LL K m).Test a) (hu : Continuous u) (Y : (LL K m).g) (g : ArchimedeanGL₃ K m) :
    RightConvolutionAction₂ ν ((LL K m).dv Y 0 a) u g = ∑ b, (((bs (K := K) (m := m)).repr Y.1 b : ℝ) : ℂ) * RightConvolutionAction₂ ν (dE b a) u g := by
  simp only [RightConvolution₃, ← integral_const_mul]
  rw [← integral_finsetSum _ fun b _ => (integrable_test_mul_translate₂ (test_dE t b) hu g).const_mul _]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [dv_eq_sum Y, Finset.sum_mul, mul_assoc]
theorem deriv_conj_eq_deriv_adjoint (t : (LL K m).Test a) (i : Inv a) {κ : ArchimedeanGL₃ K m} (hκ : κ ∈ ArchimedeanMaximalCompactGL K m) (Y : (LL K m).g) (x : ArchimedeanGL₃ K m) :
    (LL K m).dv Y 0 a (rI (κ⁻¹ * x * κ)) = (LL K m).dv ((LL K m).Ad κ⁻¹ Y) 0 a (rI x) := by
  let T : ArchimedeanMatrixAlgebra₂ K m →L[ℝ] ArchimedeanMatrixAlgebra₂ K m := ContinuousLinearMap.mulLeftRight ℝ _ (rI κ⁻¹) (rI κ)
  have hT : ∀ N, T N = rI κ⁻¹ * N * rI κ := fun N => rfl
  have e1 : a ∘ T = a := funext fun N => i κ hκ N
  have e2 := ((t.1.differentiable (by simp) (T (rI x))).hasFDerivAt.comp (rI x) T.hasFDerivAt).fderiv
  rw [e1] at e2
  have z0 : ((0 : (LL K m).g) : ArchimedeanMatrixAlgebra₂ K m) = 0 := rfl
  have rr : rI κ⁻¹ * rI κ = (1 : ArchimedeanMatrixAlgebra₂ K m) := by rw [← map_mul, inv_mul_cancel, map_one]
  simp only [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.dv, z0, mul_zero, add_zero]
  rw [e2, map_mul rI, map_mul rI]
  show _ = fderiv ℝ a (rI κ⁻¹ * rI x * rI κ) (rI κ⁻¹ * (rI κ⁻¹⁻¹ * Y.1 * rI κ⁻¹ * rI x) * rI κ)
  congr 1
  rw [inv_inv]
  simp only [← mul_assoc, rr, one_mul]
theorem law_tw (H : Law M h) (μ μ' : Par K m) : Law M fun i => Fl (h i) μ μ' := fun κ hκ i g => by
  simp only [Fl, archPowerFunction_mul_compact _ g hκ, H κ hκ i g, Finset.sum_mul, mul_assoc]
theorem transformationLaw_rightConvolutionAction (t : (LL K m).Test a) (i : Inv a) (H : Law M h) (hc : ∀ i, Continuous (h i)) : Law M fun i => RightConvolutionAction₂ ν a (h i) :=
  fun κ hκ j g => by
    show RightConvolutionAction₂ ν a (h j) (g * κ) = ∑ i, M κ j i * RightConvolutionAction₂ ν a (h i) g
    rw [rightConvolutionAction_mul_of_conj (φ' := a) (fun x => by rw [map_mul, map_mul]; exact i κ hκ _), ← rightConvolutionAction_sum t hc]
    simp only [H κ hκ j]
theorem transformationLaw_elementary_deriv (t : (LL K m).Test a) (i : Inv a) (H : Law M h) (hc : ∀ i, Continuous (h i)) :
    Law (ι := Fin (Module.finrank ℝ (ArchimedeanMatrixAlgebra₂ K m)) × ι)
      (fun κ p q => M κ p.2 q.2 * (((bs (K := K) (m := m)).repr ((LL K m).Ad κ⁻¹ (LieAlgebraBasisElement p.1)).1 q.1 : ℝ) : ℂ))
      fun p => RightConvolutionAction₂ ν (dE p.1 a) (h p.2) := fun κ hκ p g => by
  show RightConvolutionAction₂ ν ((LL K m).dv (LieAlgebraBasisElement p.1) 0 a) (h p.2) (g * κ) = _
  rw [rightConvolutionAction_mul_of_conj (deriv_conj_eq_deriv_adjoint t i hκ _)]
  simp only [H κ hκ p.2]
  rw [rightConvolutionAction_sum (t.dv _ _) hc, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rightConvolutionAction_deriv_eq_sum t (hc j), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring
theorem back (hk : IsDiscreteSeriesBlockData k) {s : ℕ} {η : Fin s → ι → ArchimedeanGL₃ K m → ℂ} {p : Fin s → (ι → ℂ) →L[ℂ] ℂ}
    (ex : ∀ h, Law M h → (∀ i, IsBlockSection e l k c (h i)) → ∀ i g, h i g = ∑ j, p j (fun i => h i 1) * η j i g)
    {c' : Par K m} (H : Law M h) (S : ∀ i, IsBlockSection e l k c' (h i)) (i g) : h i g = ∑ j, p j (fun i => h i 1) * FlatTwist₂ k c c' (η j i) g := by
  have q := ex _ (law_tw H (bp k c') (bp k c)) (fun i => ⟨sect_mul_Ph (S i).1 _, blk_flatTwist hk (S i).2 c' c⟩) i g
  have e1 : h i g = Fl (h i) (bp k c') (bp k c) g * HolomorphicParameterIntegrals.ArchimedeanSphericalPower (bp k c' - bp k c) g := by
    rw [← congrFun (flatSection_self (h i) (bp k c')) g, ← flatSection_flatSection₃ (h i) (bp k c') (bp k c) (bp k c')]; rfl
  rw [e1, q]
  simp only [Fl, parameterSection_apply_one, mul_one, Finset.sum_mul, mul_assoc]
theorem sk_sum {Y : ι → ArchimedeanGL₃ K m → ℂ} (H : ∀ i, IsKFiniteBlockSection e l k c (Y i)) (z : ι → ℂ) : IsKFiniteBlockSection e l k c fun g => ∑ i, z i * Y i g := by
  have : ∑ i, z i • Y i ∈ KFiniteBlockSectionSubmodule e l k c := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (H i)
  rwa [show ∑ i, z i • Y i = fun g => ∑ i, z i * Y i g from funext fun g => by rw [Finset.sum_apply]; rfl] at this
theorem flatSection_sum {Y : ι → ArchimedeanGL₃ K m → ℂ} (z : ι → ℂ) (μ μ' : Par K m) :
    Fl (fun g => ∑ i, z i * Y i g) μ μ' = fun g => ∑ i, z i * Fl (Y i) μ μ' g := funext fun g => by
  simp only [Fl, Finset.sum_mul, mul_assoc]
theorem exp_of (hk : IsDiscreteSeriesBlockData k) {s : ℕ} {η : Fin s → ι → ArchimedeanGL₃ K m → ℂ} {p : Fin s → (ι → ℂ) →L[ℂ] ℂ} (hη : ∀ j i, IsKFiniteBlockSection e l k c (η j i))
    (ex : ∀ h, Law M h → (∀ i, IsBlockSection e l k c (h i)) → ∀ i g, h i g = ∑ j, p j (fun i => h i 1) * η j i g)
    {Z : Par K m → ι → ArchimedeanGL₃ K m → ℂ} (H : ∀ c', Law M (Z c')) (S : ∀ c' i, IsBlockSection e l k c' (Z c' i))
    (d : ∀ i, Differentiable ℂ fun c' => Z c' i 1) (x : ι → ℂ) {X : Par K m → ArchimedeanGL₃ K m → ℂ} (hX : ∀ c' g, X c' g = ∑ i, x i * Z c' i g) :
    Exp e l k c X := by
  refine ⟨s, fun j g => ∑ i, x i * η j i g, fun j c' => p j fun i => Z c' i 1,
    fun j => ⟨sk_sum (hη j) x, (p j).differentiable.comp (differentiable_pi.2 d)⟩, fun c' g => ?_⟩
  rw [hX, Finset.sum_congr rfl fun i _ => by rw [back hk ex (H c') (S c') i g, Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [FlatTwist₂, flatSection_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem inducedSection_rt (t : (LL K m).Test φ) (S : IsBlockSection e l k c u) : IsBlockSection e l k c (RightConvolutionAction₂ ν φ u) := ⟨sect_t S.1 t, blk_rk S.1.1 S.2 t⟩
theorem blockSection_flatTwist (hk : IsDiscreteSeriesBlockData k) (S : IsBlockSection e l k c u) (c' : Par K m) : IsBlockSection e l k c' (FlatTwist₂ k c c' u) := ⟨sect_mul_Ph S.1 _, blk_flatTwist hk S.2 c c'⟩
theorem differentiable_rightConvolution_flatSection (t : (LL K m).Test φ) {μ₀ : Par K m} (S : Sect e l μ₀ u) (g : ArchimedeanGL₃ K m) :
    Differentiable ℂ fun μ => RightConvolutionAction₂ ν φ (Fl u μ₀ μ) g := (isHolomorphicPolyGrowthFamily_Rk (fa_section_mul_Ph S) (isRapidDecayKernel_of_test t)).hol g
theorem parameterFamily_mul_differentiable {F : Par K m → ArchimedeanGL₃ K m → ℂ} (H : Fa F) {q : Par K m → ℂ} (hq : Differentiable ℂ q) : Fa fun μ g => q μ * F μ g := by
  refine ⟨fun g => hq.mul (H.hol g), (hq.continuous.comp continuous_fst).mul H.cont, fun R => ?_⟩
  obtain ⟨C, r, hC⟩ := H.bd R
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Par K m) R).exists_bound_of_continuousOn hq.continuous.continuousOn
  refine ⟨B * C, r, fun μ hμ g => ?_⟩
  have b := hB μ (by simpa using hμ)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul b (hC μ hμ g) (norm_nonneg _) ((norm_nonneg _).trans b)
theorem parameterFamily_finset_sum {I : Type} (s : Finset I) {F : I → Par K m → ArchimedeanGL₃ K m → ℂ} (H : ∀ i, Fa (F i)) : Fa fun μ g => ∑ i ∈ s, F i μ g := by
  refine ⟨fun g => Differentiable.fun_sum fun i _ => (H i).hol g, continuous_finsetSum s fun i _ => (H i).cont, fun R => ?_⟩
  choose C r hC using fun i => (H i).bd R
  refine ⟨∑ i ∈ s, C i, s.sup r, fun μ hμ g => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => (hC i μ hμ g).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_ht g) (Finset.le_sup hi)) (ArchimedeanHeightBounds.C_nonneg (hC i μ hμ)))
theorem blk_sum {I : Type} (s : Finset I) {Y : I → ArchimedeanGL₃ K m → ℂ} (hc : ∀ i, Continuous (Y i)) (H : ∀ i, Blk k (Y i)) :
    Blk k fun g => ∑ i ∈ s, Y i g := by
  induction s using Finset.induction_on with
  | empty => exact fun w i j _ _ r _ p g _ => by simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact blk_add (hc a) (continuous_finsetSum _ fun i _ => hc i) (H a) ih
section mat
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {s : ℕ} {A : X → Matrix (Fin s) (Fin s) ℂ}
theorem det_d (H : ∀ i j, Differentiable ℂ fun μ => A μ i j) : Differentiable ℂ fun μ => (A μ).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun σ _ => (differentiable_const _).mul (HolomorphicParameterIntegrals.diff_prod _ _ fun i _ => H _ _)
theorem adj_d (H : ∀ i j, Differentiable ℂ fun μ => A μ i j) (i j) : Differentiable ℂ fun μ => (A μ).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine det_d fun a b => ?_
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiable_const _
  · exact H a b
theorem det_near (s : ℕ) : ∃ ε > (0 : ℝ), ∀ B : Matrix (Fin s) (Fin s) ℂ,
    (∀ i j, ‖B i j - if i = j then 1 else 0‖ < ε) → B.det ≠ 0 := by
  have hc : Continuous fun B : Fin s → Fin s → ℂ => (Matrix.of B).det :=
    (det_d (X := Fin s → Fin s → ℂ) (A := fun B => Matrix.of B) fun i j => by simp only [Matrix.of_apply]; fun_prop).continuous
  have e1 : (Matrix.of fun i j : Fin s => if i = j then (1 : ℂ) else 0).det ≠ 0 := by
    rw [show (Matrix.of fun i j : Fin s => if i = j then (1 : ℂ) else 0) = 1 from Matrix.ext fun i j => by simp [Matrix.one_apply]]
    simp
  obtain ⟨ε, e0, hε⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually_ne e1)
  exact ⟨ε, e0, fun B hB => hε (y := fun i j => B i j) ((dist_pi_lt_iff e0).2 fun i => (dist_pi_lt_iff e0).2 fun j => by
    rw [dist_eq_norm]; exact hB i j)⟩
end mat
theorem flatFamilyFiniteDimExpansion_of_sectionTuples (hT : SectionTuplesFiniteDim) : FlatFamilyFiniteDimExpansion := by
  intro K _ _ m e l k c lN ν hlN hν hk par f a s ta ia
  obtain ⟨T1, T2⟩ := hT K m e l k c lN ν hlN hν hk par
  obtain ⟨n, M, h, x, H, S, fx⟩ := T2 f s
  have ef : f = fun g => ∑ i, x i * h i g := funext fx
  have hc : ∀ c' i, Continuous (FlatTwist₂ k c c' (h i)) := fun c' i => (sect_mul_Ph (S i).1.1 _).1
  have e1 : ∀ {φ}, (LL K m).Test φ → ∀ c' g, RightConvolutionAction₂ ν φ (FlatTwist₂ k c c' f) g = ∑ i, x i * RightConvolutionAction₂ ν φ (FlatTwist₂ k c c' (h i)) g := fun t c' g => by
    rw [ef, FlatTwist₂, flatSection_sum, rightConvolutionAction_sum t (hc c')]
  refine ⟨?_, fun X => ?_⟩
  · obtain ⟨s', η, p, hη, -, ex⟩ := T1 _ M
    exact exp_of hk (fun j => (hη j).2) ex (Z := fun c' i => RightConvolutionAction₂ ν a (FlatTwist₂ k c c' (h i))) (fun c' => transformationLaw_rightConvolutionAction ta ia (law_tw H _ _) (hc c'))
      (fun c' i => inducedSection_rt ta (blockSection_flatTwist hk (S i).1 c')) (fun i => (differentiable_rightConvolution_flatSection ta (S i).1.1 1).comp (differentiable_bp k)) x (e1 ta)
  · obtain ⟨s', η, p, hη, -, ex⟩ := T1 (Fin (Module.finrank ℝ (ArchimedeanMatrixAlgebra₂ K m)) × Fin n)
      fun κ p q => M κ p.2 q.2 * (((bs (K := K) (m := m)).repr ((LL K m).Ad κ⁻¹ (LieAlgebraBasisElement p.1)).1 q.1 : ℝ) : ℂ)
    refine exp_of hk (fun j => (hη j).2) ex (Z := fun c' p => RightConvolutionAction₂ ν (dE p.1 a) (FlatTwist₂ k c c' (h p.2)))
      (fun c' => transformationLaw_elementary_deriv ta ia (law_tw H _ _) (hc c')) (fun c' p => inducedSection_rt (test_dE ta _) (blockSection_flatTwist hk (S _).1 c'))
      (fun p => (differentiable_rightConvolution_flatSection (test_dE ta _) (S _).1.1 1).comp (differentiable_bp k))
      (fun p => x p.2 * (((bs (K := K) (m := m)).repr X.1 p.1 : ℝ) : ℂ)) fun c' g => ?_
    rw [e1 (ta.dv _ _), Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rightConvolutionAction_deriv_eq_sum ta (hc c' j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
theorem repEx (hI : InvariantApproximateIdentitiesExist) (hT : SectionTuplesFiniteDim) : RepEx := by
  intro K _ _ m e l k c lN ν hlN hν hk par f s
  obtain ⟨T1, T2⟩ := hT K m e l k c lN ν hlN hν hk par
  obtain ⟨n, M, h, x, H, S, fx⟩ := T2 f s
  obtain ⟨s', η, p, hη, bi, ex⟩ := T1 _ M
  obtain ⟨ε, e0, hε⟩ := det_near s'
  have P0 : 0 ≤ ∑ j, ‖p j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have d0 : 0 < ε / (1 + ∑ j, ‖p j‖) := by positivity
  obtain ⟨a, ta, ia, ap⟩ := hI K m ν hν (Fin s' × Fin n) (fun q => η q.1 q.2) _ (fun q => ((hη q.1).2 q.2).1.1.1) d0
  obtain ⟨B, hB⟩ : ∃ B : Par K m → Matrix (Fin s') (Fin s') ℂ,
      ∀ μ j j', B μ j j' = p j fun i => RightConvolutionAction₂ ν a (Fl (η j' i) (bp k c) μ) 1 := ⟨fun μ => Matrix.of fun j j' => _, fun _ _ _ => rfl⟩
  have dB : ∀ j j', Differentiable ℂ fun μ => B μ j j' := fun j j' => by
    simp only [hB]
    exact (p j).differentiable.comp (differentiable_pi.2 fun i => differentiable_rightConvolution_flatSection ta ((hη j').2 i).1.1 1)
  have dA : ∀ j j', Differentiable ℂ fun μ => (B μ * B μ) j j' := fun j j' => by
    simp only [Matrix.mul_apply]
    exact Differentiable.fun_sum fun i _ => (dB _ _).mul (dB _ _)
  have nB : (B (bp k c)).det ≠ 0 := hε _ fun j j' => by
    rw [hB, ← bi j j', ← map_sub]
    refine ((p j).le_opNorm _).trans_lt ?_
    have b1 : ‖(fun i => RightConvolutionAction₂ ν a (Fl (η j' i) (bp k c) (bp k c)) 1) - fun i => η j' i 1‖ ≤ ε / (1 + ∑ j, ‖p j‖) :=
      (pi_norm_le_iff_of_nonneg d0.le).2 fun i => by rw [Pi.sub_apply, flatSection_self]; exact ap (j', i)
    have b2 : ‖p j‖ ≤ ∑ j, ‖p j‖ := Finset.single_le_sum (f := fun j => ‖p j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    calc _ ≤ (∑ j, ‖p j‖) * (ε / (1 + ∑ j, ‖p j‖)) := mul_le_mul b2 b1 (norm_nonneg _) P0
      _ < (1 + ∑ j, ‖p j‖) * (ε / (1 + ∑ j, ‖p j‖)) := mul_lt_mul_of_pos_right (by linarith) d0
      _ = ε := by field_simp
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Fin s' → ArchimedeanGL₃ K m → ℂ, ∀ j, ζ j = fun g => ∑ i, x i * η j i g := ⟨_, fun _ => rfl⟩
  have sζ : ∀ j, IsKFiniteBlockSection e l k c (ζ j) := fun j => hζ j ▸ sk_sum (hη j).2 x
  have cζ : ∀ μ j, Continuous (Fl (ζ j) (bp k c) μ) := fun μ j => (sect_mul_Ph (sζ j).1.1 μ).1
  have hz : ∀ c' j' g, RightConvolutionAction₂ ν a (FlatTwist₂ k c c' (ζ j')) g = ∑ j, B (bp k c') j j' * FlatTwist₂ k c c' (ζ j) g := fun c' j' g => by
    have hc : ∀ i, Continuous (FlatTwist₂ k c c' (η j' i)) := fun i => (sect_mul_Ph ((hη j').2 i).1.1 _).1
    have q := back hk ex (transformationLaw_rightConvolutionAction (ν := ν) ta ia (law_tw (hη j').1 (bp k c) (bp k c')) hc)
      (fun i => inducedSection_rt ta (blockSection_flatTwist hk ((hη j').2 i).1 c'))
    simp only [hζ, FlatTwist₂, flatSection_sum]
    rw [rightConvolutionAction_sum ta hc, Finset.sum_congr rfl fun i _ => by rw [q i g, Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hG : ∀ c' (z : Fin s' → ℂ), RightConvolutionAction₂ ν a (fun g => ∑ j, z j * Fl (ζ j) (bp k c) (bp k c') g) =
      fun g => ∑ j, (B (bp k c') *ᵥ z) j * Fl (ζ j) (bp k c) (bp k c') g := fun c' z => funext fun g => by
    rw [rightConvolutionAction_sum ta (cζ _), Finset.sum_congr rfl fun j' _ => by rw [hz c' j' g, Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨y, hy⟩ : ∃ y : Fin s' → ℂ, ∀ j, y j = p j fun i => h i 1 := ⟨_, fun _ => rfl⟩
  have fy : f = fun g => ∑ j, y j * ζ j g := funext fun g => by
    rw [fx, Finset.sum_congr rfl fun i _ => by rw [ex h H (fun i => (S i).1) i g, Finset.mul_sum], Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hζ, hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun c' => (B (bp k c') * B (bp k c')).det, a,
    fun μ g => ∑ j, ((B μ * B μ).adjugate *ᵥ y) j * Fl (ζ j) (bp k c) μ g, (det_d dA).comp (differentiable_bp k),
    by simp only [Matrix.det_mul]; exact mul_ne_zero nB nB, ta, ia, parameterFamily_finset_sum _ fun j => parameterFamily_mul_differentiable (fa_section_mul_Ph (sζ j).1.1) ?_,
    fun μ => sect_sum _ fun j => ArchimedeanHeightBounds.sect_smul (sect_mul_Ph (sζ j).1.1 μ) _,
    fun c' => blk_sum _ (fun j => continuous_const.mul (cζ _ j)) fun j => blk_smul _ (blk_flatTwist hk (sζ j).1.2 c c'), ?_, fun c' g => ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact Differentiable.fun_sum fun i _ => (adj_d dA _ _).mul_const _
  · rw [hG]
    simp only [flatSection_self]
    exact sk_sum sζ _
  · rw [hG, hG, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    conv_rhs => rw [fy, FlatTwist₂, flatSection_sum]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
end FontaineMazurTheory.J.E
theorem FontaineMazurTheory.J.expansionsOfApproximateIdentities_holds : FontaineMazurTheory.J.ExpansionsOfApproximateIdentities := fun hI hT => ⟨FontaineMazurTheory.J.E.repEx hI hT, FontaineMazurTheory.J.E.flatFamilyFiniteDimExpansion_of_sectionTuples hT⟩
