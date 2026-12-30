import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.Reduction
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.NormalHeckeOperators
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal NNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace HeckeKernelData
open E4 E8 VectorValuedFunctions MatrixUnitOperators WeightRatios PlaceKernelPeriodization
theorem sum_single {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [MeasurableSpace X]
    {l : Measure X} (r : ℕ) (φ : X → ℂ) (f : Fin r → X → F) (k : Fin r) :
    ∑ m, ∫ x, (if k = m then φ x else 0) • f m x ∂l = ∫ x, φ x • f k x ∂l := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro m _ hm
    simp [hm.symm]
  · simp
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) {V : Finset (Pl E)}
theorem hkP_measurable_integrable_compact_support (hJ : TwistedTraceFormula.IsLevel J) (P : MvPolynomial (V × Fin (n + 1)) ℂ) :
    Measurable (hkP d J V P) ∧ Integrable (hkP d J V P) d.μf ∧
      ∃ S : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))), IsCompact S ∧ ∀ y, hkP d J V P y ≠ 0 → y ∈ S := by
  haveI := d.lgF
  haveI := d.hf
  obtain ⟨ι, f, c, a, h⟩ := S.CompactIdempotent.hP_tr P
  have e : hkP d J V P = fun y => ∑ i, c i * S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J) (y * (e0 E (n + 1)).symm (a i)) := by
    rw [S.CompactIdempotent.hkP_eq_hkF, h, S.CompactIdempotent.hkF_sum_translate, S.CompactIdempotent.hkF_eps_eq_compactIdempotent]
  have hm : Measurable (S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J)) := by
    rw [S.CompactIdempotent.compactIdempotent_eq_indicator d.μf (S.CompactIdempotent.K1_open J hJ)]
    exact measurable_const.indicator (S.CompactIdempotent.K1_open J hJ).measurableSet
  refine ⟨?_, ?_, ⋃ i, (fun y => y * ((e0 E (n + 1)).symm (a i))⁻¹) '' (S.CompactIdempotent.K1 J : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))),
    isCompact_iUnion fun i => (S.CompactIdempotent.K1_compact J hJ).image (continuous_mul_right _), fun y hy => ?_⟩
  · rw [e]
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hm.comp (measurable_mul_const _))
  · rw [S.CompactIdempotent.hkP_eq_hkF]
    exact S.CompactIdempotent.integrable_hkF_hP d J hJ P
  · rw [e] at hy
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have h1 : y * (e0 E (n + 1)).symm (a i) ∈ S.CompactIdempotent.K1 J := by
      by_contra hn
      refine hi ?_
      simp [S.CompactIdempotent.eK, hn]
    exact Set.mem_iUnion.2 ⟨i, _, h1, by simp⟩
variable (l : AlgebraicWeight₂ (A0 E n))
def scalarDiagonalKernel (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (k m : Fin (rI l)) (y : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) : ℂ := if k = m then φ y else 0
def VectorFiniteOperator (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (G : d.g.H → EuclideanSpace ℂ (Fin (rI l))) (a : d.g.H) :
    EuclideanSpace ℂ (Fin (rI l)) := WithLp.toLp 2 fun k => opFinF d φ (cochainIndexedFunction l G) a ((eI l).symm k)
variable {l}
theorem scalarDiagonalKernel_self (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (k : Fin (rI l)) : scalarDiagonalKernel l φ k k = φ := funext fun y => if_pos rfl
theorem bF_eq_zero_of_ne {φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} {k m : Fin (rI l)} (h : k ≠ m) : scalarDiagonalKernel l φ k m = fun _ => 0 :=
  funext fun y => if_neg h
theorem finiteVectorOperator_apply (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (G : d.g.H → EuclideanSpace ℂ (Fin (rI l))) (y : d.g.H) (k) :
    VectorFiniteOperator d l φ G y k = ∫ x, ∑ m, scalarDiagonalKernel l φ k m x * G (y * UnitaryBaseChange.Glob.j2 d.g x) m ∂d.μf := by
  unfold VectorFiniteOperator
  rw [toLp_c]
  unfold opFinF cochainIndexedFunction
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [scalarDiagonalKernel]
theorem j2_cont : Continuous (UnitaryBaseChange.Glob.j2 d.g) :=
  (UnitaryBaseChange.Glob.e d.g).symm.continuous.comp (continuous_const.prodMk continuous_id)
theorem hc_fin {φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hφ : Integrable φ d.μf)
    (c : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) (k : Fin (rI l)) :
    (opFin d (fun i => Fin (l.d i) × Fin (l.d i)) φ c).ofLp ((eI l).symm k) = ∑ m, ∫ x, scalarDiagonalKernel l φ k m x •
      π0 (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (UnitaryBaseChange.Glob.j2 d.g x) (c.ofLp ((eI l).symm m)) ∂d.μf := by
  haveI := d.lgF
  have e1 : (opFin d (fun i => Fin (l.d i) × Fin (l.d i)) φ c).ofLp ((eI l).symm k) =
      SimpleTraceFormula.Op (L2f d) d.μf φ (c.ofLp ((eI l).symm k)) := rfl
  have e2 := PlacewiseOperatorProducts.Op_ap (L2f d) d.μf hφ (c.ofLp ((eI l).symm k))
  exact e1.trans (e2.trans (sum_single (rI l) φ (fun m x => π0 (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (UnitaryBaseChange.Glob.j2 d.g x)
    (c.ofLp ((eI l).symm m))) k).symm)
theorem heckeOperator_ae_eq_weight_smul (hJ : TwistedTraceFormula.IsLevel J) (P : MvPolynomial (V × Fin (n + 1)) ℂ)
    (K : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) →L[ℂ] GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))
    (hK : ∀ c, K c = opFin d (fun i => Fin (l.d i) × Fin (l.d i)) (hkP d J V P) c) (M : ℕ) :
    (∀ G G', G =ᵐ[d.g.μ] G' → VectorFiniteOperator d l (hkP d J V P) G =ᵐ[d.g.μ.restrict d.g.D] VectorFiniteOperator d l (hkP d J V P) G') ∧
    (∀ c, (CochainToL2Isometry d l (K c) : d.g.H → EuclideanSpace ℂ (Fin (rI l))) =ᵐ[d.g.μ.restrict d.g.D]
      VectorFiniteOperator d l (hkP d J V P) (per d.g.Γ d.g.D (CochainToL2Isometry d l c))) ∧
    ∃ B' : VectorValuedL2Domain d l →L[ℂ] VectorValuedL2Domain d l, ∀ u, (B' u : d.g.H → EuclideanSpace ℂ (Fin (rI l))) =ᵐ[d.g.μ.restrict d.g.D]
      fun y => inverseHeightPowerWeight d M y • VectorFiniteOperator d l (hkP d J V P) (gu d.g.Γ d.g.D (inverseHeightPowerWeight d M) u) y := by
  haveI := d.lgF
  haveI := d.hf
  have hfin : IsFiniteMeasure (d.g.μ.restrict d.g.D) := ⟨by rw [Measure.restrict_apply_univ]; exact d.g.vol⟩
  have hdata := hkP_measurable_integrable_compact_support d J hJ P
  obtain ⟨hm, hint, S0, hS0, hS⟩ := hdata
  have hΩ : IsCompact ((UnitaryBaseChange.Glob.j2 d.g) '' S0) := hS0.image (j2_cont d)
  have hw := exists_wM_le_mul_of_isCompact d hΩ M
  obtain ⟨Cw, hCw⟩ := hw
  have hbm : ∀ k m : Fin (rI l), Measurable (scalarDiagonalKernel l (hkP d J V P) k m) := fun k m => by
    by_cases h : k = m
    · subst h
      rw [scalarDiagonalKernel_self]
      exact hm
    · rw [bF_eq_zero_of_ne h]
      exact measurable_const
  have hbi : ∀ k m : Fin (rI l), Integrable (scalarDiagonalKernel l (hkP d J V P) k m) d.μf := fun k m => by
    by_cases h : k = m
    · subst h
      rw [scalarDiagonalKernel_self]
      exact hint
    · rw [bF_eq_zero_of_ne h]
      exact integrable_zero _ _ _
  have hi : ∀ (c : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))) k m, Integrable (fun x => scalarDiagonalKernel l (hkP d J V P) k m x •
      π0 (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (UnitaryBaseChange.Glob.j2 d.g x) (c.ofLp ((eI l).symm m))) d.μf := fun c k m =>
    integrable_smul_of_norm_eq_const (hbi k m) (((L2A d).cont _).comp (j2_cont d))
      (fun x => π0_norm (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) d.g.hD _ _)
  refine pack (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (eI l) d.g.hD (j2_cont d).measurable hbm hbi
    (Ω := (UnitaryBaseChange.Glob.j2 d.g) '' S0) (fun x k m h => ⟨x, hS x ?_, rfl⟩)
    (OperatorFamilyProduct.heightWeight_pos d M) (OperatorFamilyProduct.measurable_wM d M) (fun γ hγ a => OperatorFamilyProduct.wM_mul_left_of_mem d M hγ a) hCw (VectorFiniteOperator d l (hkP d J V P)) (finiteVectorOperator_apply d _) K
    hi fun c k => (congrArg (fun u : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)) => u.ofLp ((eI l).symm k)) (hK c)).trans
      (hc_fin d hint c k)
  intro h0
  exact h (by simp [scalarDiagonalKernel, h0])
end HeckeKernelData
end S
theorem S.operatorFamilyPointwiseRealisation_holds : S.OperatorFamilyPointwiseRealisation := by
  intro E _ _ n d l μ hμ hU J hJ V hV1 hV2 Q zQ hQ Kq Kz hK j
  rcases j with p | i | t
  · have h := fun M => HeckeKernelData.heckeOperator_ae_eq_weight_smul d J hJ (MvPolynomial.X p) (S.HeckeKernelFamily d l J V Kq Kz (Sum.inl p)) (fun c => rfl) M
    exact ⟨(h 0).1, (h 0).2.1, fun M => (h M).2.2⟩
  · have h := fun M => PlaceKernelPeriodization.plT d hμ (hQ.1 i) (S.HeckeKernelFamily d l J V Kq Kz (Sum.inr (Sum.inl i))) (hK.1 i) M
    exact ⟨(h 0).1, (h 0).2.1, fun M => (h M).2.2⟩
  · have h := fun M => PlaceKernelPeriodization.plT d hμ (hQ.2.2.1 t.1 t.2.1 t.2.2) (S.HeckeKernelFamily d l J V Kq Kz (Sum.inr (Sum.inr t)))
      (hK.2 t.1 t.2.1 t.2.2) M
    exact ⟨(h 0).1, (h 0).2.1, fun M => (h M).2.2⟩
end TwistedTraceFormula
