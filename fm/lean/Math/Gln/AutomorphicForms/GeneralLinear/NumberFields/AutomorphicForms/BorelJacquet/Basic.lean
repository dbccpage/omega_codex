import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.HilbertSums
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

variable (μ η U J) in
structure Base : Prop where
  hn : 0 < n
  hμ : IsInvariant μ
  hη : IsUnitary η
  ms : Spectrum.QuotientProbabilityMeasure μ
  ct : Spectrum.SquareIntegrableConstantTerms n η
  dic : Spectrum.CuspSpaceDictionary μ η
  spectralCompleteness : Spectrum.CuspidalSquareIntegrableComplete n η
  sm : Spectrum.CuspidalSmoothing n η
  vec : Spectrum.St_vec η U J
  sp : Spectrum.IsCuspidalSpace μ η U J
  ex : Spectrum.Exhausts η U J

theorem atInf_eq : (atInf : (Lie k n)ˣ →* G k n) = jE := rfl
theorem infPart_eq : (infPart : G k n →* (Lie k n)ˣ) = glInfiniteComponent := rfl
theorem inf_at (x : (Lie k n)ˣ) : infPart (atInf x : G k n) = x := ((adelicAnalysis_aux_three_holds k n).jE x).1
theorem R_R (x y : G k n) (φ : G k n → ℂ) : R x (R y φ) = R (x * y) φ := funext fun g => by simp only [R, mul_assoc]
theorem R_one (φ : G k n → ℂ) : R 1 φ = φ := funext fun g => by simp only [R, mul_one]
theorem maximalCompactInclusion_mul (a b : unitary (Lie k n)) : maximalCompactInclusion (a * b) = maximalCompactInclusion a * maximalCompactInclusion b := by simp only [maximalCompactInclusion, map_mul]
theorem inMax_maximalCompactInclusion (κ : unitary (Lie k n)) : InMax (maximalCompactInclusion κ) :=
  ⟨by rw [maximalCompactInclusion, inf_at]; exact κ.2, fun v => by rw [maximalCompactInclusion, atInf_eq, ((adelicAnalysis_aux_three_holds k n).jE _).2 v]; exact one_mem _⟩
theorem inf_near {M : (Ad k)ˣ} {y : G k n} (h : Near Set.univ 0 M y) : infPart y = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))
theorem inMax_near {M : (Ad k)ˣ} {y : G k n} (h : Near Set.univ 0 M y) : InMax y :=
  ⟨by rw [inf_near h]; exact one_mem _, fun v => (h.2.2 v).1⟩

theorem closedF {X ι : Type} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] {l : Filter ι} [l.NeBot] {f : ι → X → ℂ} {φ : X → ℂ}
    (h : ∀ᶠ i in l, f i ∈ V) (t : Tendsto f l (𝓝 φ)) : φ ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto t h
theorem closedP {P : (G k n → ℂ) → Prop} (s : IsSub P) (d : FiniteSpan {φ | P φ}) {f : ℕ → G k n → ℂ} {φ : G k n → ℂ}
    (h : ∀ i, P (f i)) (t : Tendsto f atTop (𝓝 φ)) : P φ := by
  obtain ⟨V, hV⟩ := s
  have : {φ | P φ} = (V : Set (G k n → ℂ)) := Set.ext fun φ => (hV φ).symm
  rw [FiniteSpan, this, Submodule.span_eq] at d
  exact (hV φ).1 (closedF V (.of_forall fun i => (hV _).2 (h i)) t)

theorem pl_coe_eq_aeval {P : Submodule ℂ (G k n → ℂ)} {A : (G k n → ℂ) → G k n → ℂ} (T : Module.End ℂ P) (h : ∀ φ, (T φ).1 = A φ.1)
    (p : Polynomial ℂ) (φ : P) : pl A p φ.1 = (Polynomial.aeval T p φ).1 := by
  have : ∀ m (φ : P), A^[m] φ.1 = ((T ^ m) φ).1 := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => intro φ; rw [Function.iterate_succ_apply, ← h, ih, pow_succ]; rfl
  simp only [pl, Polynomial.aeval_endomorphism, Polynomial.sum, this, Submodule.coe_sum, Submodule.coe_smul]

theorem common (h : St_lie k n) {φ ψ : G k n → ℂ} (a : HasLevel φ) (b : HasLevel ψ) : ∃ M, Lev Set.univ M φ ∧ Lev Set.univ M ψ :=
  let ⟨_, m, f⟩ := a; let ⟨_, m', f'⟩ := b; let ⟨M, hM⟩ := h.1 _ (inter_mem m m')
  ⟨M, hM φ fun y hy => f y hy.1, hM ψ fun y hy => f' y hy.2⟩

theorem integrable_convolution_integrand₃ {β f : G k n → ℂ} (h : IsContinuousCompactSupport₄ β) (c : Continuous f) (g : G k n) : Integrable (fun y => β y * f (g * y)) Measure.haar :=
  (h.1.mul (c.comp (continuous_const_mul g))).integrable_of_hasCompactSupport h.2.mul_right
theorem convolution_add_of_continuous {β f f' : G k n → ℂ} (h : IsContinuousCompactSupport₄ β) (c : Continuous f) (c' : Continuous f') : rightConvolution₆ β (f + f') = rightConvolution₆ β f + rightConvolution₆ β f' :=
  funext fun g => by
    simp only [rightConvolution₆, Pi.add_apply, mul_add]; exact integral_add (integrable_convolution_integrand₃ h c g) (integrable_convolution_integrand₃ h c' g)
theorem convolution_smul_right (β f : G k n → ℂ) (a : ℂ) : rightConvolution₆ β (a • f) = a • rightConvolution₆ β f := funext fun g => by
  simp only [rightConvolution₆, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]; exact integral_const_mul _ _
theorem convolution_zero_right (β : G k n → ℂ) : rightConvolution₆ β 0 = 0 := funext fun g => by simp [rightConvolution₆]
theorem convolution_finset_sum {ι : Type} {β : G k n → ℂ} (h : IsContinuousCompactSupport₄ β) (s : Finset ι) {f : ι → G k n → ℂ} (c : ∀ i, Continuous (f i)) :
    rightConvolution₆ β (∑ i ∈ s, f i) = ∑ i ∈ s, rightConvolution₆ β (f i) := funext fun g => by
  simp only [rightConvolution₆, Finset.sum_apply, Finset.mul_sum]; exact integral_finsetSum _ fun i _ => integrable_convolution_integrand₃ h (c i) g

theorem Good.lev {β f : G k n → ℂ} (h : Good η β) {M : (Ad k)ˣ} (l : Lev Set.univ M f) : Lev Set.univ M (rightConvolution₆ β f) := fun y g hy => by
  have := congrFun (h.convolutionCommMaximalCompact y f (inMax_near hy)) g
  rw [show R y f = f from funext fun g => l y g hy] at this
  exact this.symm
theorem Good.ty {β f : G k n → ℂ} (h : Good η β) {d : ℕ} {ρ : unitary (Lie k n) →* Matrix (Fin d) (Fin d) ℂ} (c : Continuous f) (t : HasUnitaryGroupType ρ f) :
    HasUnitaryGroupType ρ (rightConvolution₆ β f) := fun a ha => by
  have := congrArg (rightConvolution₆ β) (t a ha)
  rw [convolution_zero_right, Finsupp.sum, convolution_finset_sum h.cc.1 _ (f := fun κ => a κ • R (maximalCompactInclusion κ) f) fun κ => (c.comp (continuous_mul_const _)).const_smul _] at this
  simpa only [Finsupp.sum, convolution_smul_right, h.convolutionCommMaximalCompact _ f (inMax_maximalCompactInclusion _)] using this

theorem Base.inn (b : Base η μ U J) {f f' : G k n → ℂ} (h : Spectrum.LL η f) (h' : Spectrum.LL η f') : ⟪J f', J f⟫_ℂ = sc f f' :=
  (b.sp.product f f' ((b.dic.2.1 f).2 h) ((b.dic.2.1 f').2 h')).trans (b.dic.2.2.2 f f' h.1 h'.1)
theorem Base.form (b : Base η μ U J) {φ : G k n → ℂ} (c : IsCuspForm φ) (z : Central η φ) : Spectrum.LL η φ :=
  (b.dic.2.1 φ).1 ((b.dic.1.forms φ).1 ⟨c, z⟩).1
theorem Base.act (b : Base η μ U J) {f : G k n → ℂ} (h : Spectrum.LL η f) (y : G k n) : Spectrum.LL η (R y f) ∧ J (R y f) = U y (J f) :=
  ⟨b.spectralCompleteness.2.1 f y h, (b.sp.act f y ((b.dic.2.1 f).2 h)).2.symm⟩
theorem Base.smooth (b : Base η μ U J) {W : Submodule ℂ H} (h : IsSubrep U W) {f β : G k n → ℂ} (hf : Spectrum.LL η f) (hβ : IsContinuousCompactSupport₄ β)
    (m : J f ∈ W) : J (rightConvolution₆ β f) ∈ W := by
  have : CompleteSpace W := h.1.completeSpace_coe
  rw [← W.orthogonal_orthogonal]
  intro ζ hζ
  obtain ⟨f', h', rfl⟩ := b.sp.onto ζ
  replace h' := (b.dic.2.1 f').1 h'
  obtain ⟨-, -, l, s⟩ := b.sm f β hf hβ
  rw [b.inn l h', s f' h'.1]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  change β y * sc (R y f) f' = 0
  rw [← b.inn (b.act hf y).1 h', (b.act hf y).2, Submodule.inner_left_of_mem_orthogonal (h.2 y _ m) hζ, mul_zero]
end GeneralLinearForms.BorelJacquet
