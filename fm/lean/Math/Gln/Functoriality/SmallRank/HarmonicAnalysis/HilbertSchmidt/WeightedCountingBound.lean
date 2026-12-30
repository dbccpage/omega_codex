import Gln.Functoriality.SmallRank.HarmonicAnalysis.HilbertSchmidt.TruncatedBound
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.PointwiseOperators
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.CountingBound
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.NormalisedPolygon
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.MeasureLemmas
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.NormalHeckeOperators
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.KernelEntries
import Gln.Functoriality.SmallRank.HarmonicAnalysis.HilbertSchmidt.ConvolutionBlocks
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.Reduction
import Gln.Functoriality.SmallRank.TraceFormula.GeneralisedEigenfunctions.WeightedKernels
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspFormInvariance
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.EmptyLevel
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.Involution
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
import Gln.Functoriality.SmallRank.HarmonicAnalysis.HilbertSchmidt.BlockKernel
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator Pointwise ENNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SimpleTraceFormula SimpleTraceFormula.SimpleTraceFormulaKernel TwistedTraceFormula.ProductIntegratedOperator TwistedTraceFormula.HilbertSchmidtConvolution TwistedTraceFormula.C TwistedTraceFormula.C.EmptyLevelBound
namespace WeightedCountingBound
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n)
theorem qv_add_one_le_htG (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) (i : Fin ((n + 1) / 2)) : halfPolygonVector deg2 x i + 1 ≤ S.htG d x := by
  have h0 : ∀ j, 0 ≤ halfPolygonVector deg2 (N := n + 1) x j := fun j => LevelDataPolygons.qv_apply_nonneg deg2 x j
  have := Finset.single_le_sum (f := fun j => halfPolygonVector deg2 (N := n + 1) x j) (fun j _ => h0 j) (Finset.mem_univ i)
  simp only [S.htG]
  show _ ≤ 1 + ∑ j, halfPolygonVector deg2 (N := n + 1) x j
  linarith
theorem ht_one (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) : 1 ≤ S.htG d x := by
  have h0 : ∀ j, 0 ≤ halfPolygonVector deg2 (N := n + 1) x j := fun j => LevelDataPolygons.qv_apply_nonneg deg2 x j
  show 1 ≤ 1 + ∑ j, halfPolygonVector deg2 (N := n + 1) x j
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => h0 j]
theorem FT_eq_one_of_htG_le {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (x : AutomorphicRepresentationsGL.GA E (Fin (n + 1))) {T : ℝ} (hT : S.htG d x ≤ T) :
    FT deg2 χ T x = 1 := by
  have hT1 : 0 < T := lt_of_lt_of_le one_pos ((ht_one d x).trans hT)
  refine Finset.prod_eq_one fun i _ => hχ.one _ ?_
  have h1 := qv_add_one_le_htG d x i
  have h2 : halfPolygonVector deg2 x i / T ≤ 1 := (div_le_one hT1).2 (by linarith)
  have hi : ((i : ℕ) + 1) * 2 ≤ n + 1 := by
    have := i.2
    omega
  have h3 : (1 : ℝ) ≤ ((i : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) - (i + 1)) := by
    have a1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      linarith
    have a2 : (((i : ℕ) : ℝ) + 1) * 2 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hi
    nlinarith
  linarith
theorem geo_bd (M k j : ℕ) (hM : k + 1 ≤ 2 * M) :
    (((2 : ℝ) ^ (2 * M))⁻¹) ^ j * (1 + 2 ^ j) ^ k ≤ 2 ^ k * (1 / 2) ^ j := by
  have h1 : ((1 : ℝ) + 2 ^ j) ^ k ≤ 2 ^ k * (2 ^ k) ^ j := by
    have a : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    calc ((1 : ℝ) + 2 ^ j) ^ k ≤ (2 * 2 ^ j) ^ k := by gcongr; linarith
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j k]
  have h2 : (((2 : ℝ) ^ (2 * M))⁻¹) * 2 ^ k ≤ 1 / 2 := by
    have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (2 * M) := pow_le_pow_right₀ (by norm_num) hM
    rw [pow_succ] at this
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  calc _ ≤ (((2 : ℝ) ^ (2 * M))⁻¹) ^ j * (2 ^ k * (2 ^ k) ^ j) := by gcongr
    _ = 2 ^ k * ((((2 : ℝ) ^ (2 * M))⁻¹) * 2 ^ k) ^ j := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr
theorem weighted_count_lintegral_ne_top {U : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1)))} (hU : IsCompact U) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∫⁻ x in d.D, ENNReal.ofReal (((S.htG d x ^ M)⁻¹) ^ 2 *
      ConjugateCount (Gam E (n + 1) (Real.log 2)) U x) ∂d.μ ≠ ⊤ := by
  have := d.hS.lgA
  have := d.haar
  have := d.cnt
  obtain ⟨α, hα⟩ := (HilbertSchmidtConvolution.exists_weighted_fundamentalDomain d).2
  have hχ := prof_smoothCutoffProfile
  obtain ⟨C, k, hCk⟩ := cnt deg1 deg2 dual (cpt deg1) E (n + 1) (μ0 d) α smoothCutoffProfile U (μ0_haar d) hα hχ hU
  refine ⟨k + 1, fun M hM => ?_⟩
  set Γ := Gam E (n + 1) (Real.log 2) with hΓd
  have hNm : Measurable (ConjugateCount Γ U) := measurable_Nc hU.measurableSet
  have hN0 := conjCount_Nc_nonneg Γ U
  let Fj : ℕ → AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → ℝ := fun j x => FT deg2 smoothCutoffProfile ((2 : ℝ) ^ j) x
  have hFp := fun j => TwistedTraceFormula.C.truncationInvariantCompactSupport_holds E n deg2 smoothCutoffProfile hχ ((2 : ℝ) ^ j) (by positivity)
  have hF0 : ∀ j x, 0 ≤ Fj j x := fun j x => ((hFp j).2.2.1 x).1
  have hFm : ∀ j, Measurable (Fj j) := fun j => (hFp j).2.1
  have hI : ∀ j, ∫⁻ x in d.D, ENNReal.ofReal (Fj j x * ConjugateCount Γ U x) ∂d.μ ≤ ENNReal.ofReal (C * (1 + 2 ^ j) ^ k) := by
    intro j
    obtain ⟨Fi, Fm, Fb, Ω, hΩ, Fs⟩ := hFp j
    obtain ⟨h1, h2⟩ := I_eq d hα Fm (fun x => (Fb x).1) (fun x => (Fb x).2) Fi hΩ Fs hU
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (.of_forall fun x => mul_nonneg (Fb x).1 (hN0 x))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hCk ((2 : ℝ) ^ j) (one_le_pow₀ (by norm_num))
    rw [h2]
    exact this
  set c : ℕ → ℝ := fun j => 2 ^ (2 * M) * (((2 : ℝ) ^ (2 * M))⁻¹) ^ j with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => by positivity
  have hpt : ∀ x, ENNReal.ofReal (((S.htG d x ^ M)⁻¹) ^ 2 * ConjugateCount Γ U x) ≤
      ∑' j, ENNReal.ofReal (c j) * ENNReal.ofReal (Fj j x * ConjugateCount Γ U x) := by
    intro x
    have h1 := ht_one d x
    obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near h1 (one_lt_two)
    refine le_trans ?_ (ENNReal.le_tsum (m + 1))
    rw [← ENNReal.ofReal_mul (hc0 _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Fj (m + 1) x = 1 := FT_eq_one_of_htG_le d hχ x hm2.le
    rw [e1, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hN0 x)
    have h2m : (0 : ℝ) < 2 ^ (2 * M) := by positivity
    have e2 : c (m + 1) = (((2 : ℝ) ^ (2 * M))⁻¹) ^ m := by
      simp only [hc, pow_succ]
      field_simp
    rw [e2, inv_pow, inv_pow]
    refine inv_anti₀ (by positivity) ?_
    calc ((2 : ℝ) ^ (2 * M)) ^ m = (2 ^ m) ^ (M * 2) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ S.htG d x ^ (M * 2) := by gcongr
      _ = _ := pow_mul _ _ _
  have hsum : Summable fun j : ℕ => 2 ^ (2 * M) * (|C| * (2 ^ k * (1 / 2 : ℝ) ^ j)) :=
    (summable_geometric_two.mul_left _).mul_left _ |>.mul_left _
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hpt)
  have hmj : ∀ j, Measurable fun a => ENNReal.ofReal (Fj j a * ConjugateCount Γ U a) := fun j => ((hFm j).mul hNm).ennreal_ofReal
  rw [lintegral_tsum fun j => ((hmj j).const_mul _).aemeasurable]
  refine ne_top_of_le_ne_top (b := ∑' j : ℕ, ENNReal.ofReal (2 ^ (2 * M) * (|C| * (2 ^ k * (1 / 2 : ℝ) ^ j)))) ?_ ?_
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [lintegral_const_mul _ (hmj j)]
  calc _ ≤ ENNReal.ofReal (c j) * ENNReal.ofReal (C * (1 + 2 ^ j) ^ k) := by gcongr; exact hI j
    _ = ENNReal.ofReal (c j * (C * (1 + 2 ^ j) ^ k)) := (ENNReal.ofReal_mul (hc0 _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
  have g := geo_bd M k j (by omega)
  have hp : (0 : ℝ) ≤ (1 + 2 ^ j) ^ k := by positivity
  calc c j * (C * (1 + 2 ^ j) ^ k) ≤ c j * (|C| * (1 + 2 ^ j) ^ k) := by
        gcongr; exact le_abs_self C
    _ = 2 ^ (2 * M) * (|C| * ((((2 : ℝ) ^ (2 * M))⁻¹) ^ j * (1 + 2 ^ j) ^ k)) := by simp only [hc]; ring
    _ ≤ _ := by gcongr
end WeightedCountingBound
end TwistedTraceFormula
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
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
attribute [local instance] ProductIntegratedOperator.lgC
namespace TruncatedKernelOperator
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem j2c : Continuous (UnitaryBaseChange.Glob.j2 d.g) :=
  d.g.e.symm.continuous.comp (continuous_const.prodMk continuous_id)
theorem jPm (i) : Continuous (jP d i) := continuous_jP d i
theorem lcc_eK_of_isLevel [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (hJ : TwistedTraceFormula.IsLevel J) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J)) := by
  have := d.hf
  constructor
  · rw [S.CompactIdempotent.compactIdempotent_eq_indicator d.μf (S.CompactIdempotent.K1_open J hJ)]
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    by_cases hx : x ∈ (S.CompactIdempotent.K1 J : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))))
    · exact ⟨_, S.CompactIdempotent.K1_open J hJ, hx, fun y hy => by simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy]⟩
    · exact ⟨_, (S.CompactIdempotent.K1_compact J hJ).isClosed.isOpen_compl, hx, fun y hy => by
        simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]⟩
  · exact HasCompactSupport.intro (S.CompactIdempotent.K1_compact J hJ) fun x hx => S.CompactIdempotent.compactIdempotent_eq_zero_of_notMem d.μf hx
theorem lcc_hkP_of_isLevel (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E)) (hJ : TwistedTraceFormula.IsLevel J)
    (P : MvPolynomial (V × Fin (n + 1)) ℂ) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (hkP d J V P) := by
  obtain ⟨ι, f, c, a, h⟩ := S.CompactIdempotent.hP_tr P
  rw [S.CompactIdempotent.hkP_eq_hkF, h, S.CompactIdempotent.hkF_sum_translate, S.CompactIdempotent.hkF_eps_eq_compactIdempotent]
  have := d.lgF
  have := d.hf
  have hK : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J)) := lcc_eK_of_isLevel d J hJ
  have := (HeckeMultiplicativity₂.LC (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))).sum_mem (t := Finset.univ)
    (f := fun i => c i • fun y => S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J) (y * (e0 E (n + 1)).symm (a i)))
    fun i _ => (HeckeMultiplicativity₂.LC _).smul_mem _ (HeckeMultiplicativity₂.locallyConstantCompact_comp_mul_right hK _)
  have e : (fun y => ∑ i, c i * S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J) (y * (e0 E (n + 1)).symm (a i))) =
      ∑ i, c i • fun y => S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J) (y * (e0 E (n + 1)).symm (a i)) := by
    funext y
    simp [Finset.sum_apply]
  rw [e]
  exact this
variable {ι : Type}
theorem opFinF_congr_ae [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] [SFinite d.μf] (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) {G G' : d.g.H → ι → ℂ} (h : ∀ᵐ a ∂d.g.μ, G a = G' a) :
    ∀ᵐ a ∂d.g.μ, ∀ p, opFinF d φ G a p = opFinF d φ G' a p := by
  filter_upwards [ae_ae d.g.μ d.μf (j2c d).measurable h] with a ha p
  refine integral_congr_ae ?_
  filter_upwards [ha] with y hy
  simp only [hy]
theorem continuous_opFinF [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] {φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ} (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) {G : d.g.H → ι → ℂ} (hG : ∀ p, Continuous fun a => G a p) (p : ι) :
    Continuous fun a => opFinF d φ G a p := by
  have := d.hf
  refine cont_int d.μf hφ.2 ?_ fun a x hx => ?_
  · refine (hφ.1.continuous.comp continuous_snd).mul ((hG p).comp (continuous_fst.mul ((j2c d).comp continuous_snd)))
  · simp [image_eq_zero_of_notMem_tsupport hx]
variable {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
theorem placeKernelPointwise_congr_ae (μ : Measure (GC (n + 1))) [SFinite μ] (i) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i))
    {G G' : d.g.H → IxC E n δ → ℂ} (h : ∀ᵐ a ∂d.g.μ, G a = G' a) :
    ∀ᵐ a ∂d.g.μ, ∀ p, placeKernelPointwise d μ i B G a p = placeKernelPointwise d μ i B G' a p := by
  filter_upwards [ae_ae d.g.μ μ (jPm d i).measurable h] with a ha p
  refine integral_congr_ae ?_
  filter_upwards [ha] with y hy
  simp only [hy]
theorem continuous_placeKernelPointwise (μ : Measure (GC (n + 1))) [μ.IsHaarMeasure] (i) {w : (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B : GC (n + 1) → CochainMatrix (n + 1) (δ i)}
    (hB : Ker w B) {G : d.g.H → IxC E n δ → ℂ} (hG : ∀ p, Continuous fun a => G a p) (p) :
    Continuous fun a => placeKernelPointwise d μ i B G a p := by
  refine cont_int μ hB.cs ?_ fun a x hx => ?_
  · refine continuous_finsetSum _ fun q _ => ?_
    exact ((BumpSmoothing.ker_cont hB _ _).comp continuous_snd).mul
      ((hG _).comp (continuous_fst.mul ((jPm d i).comp continuous_snd)))
  · have : B x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [this]
end TruncatedKernelOperator
theorem TruncatedKernelOperator.regV2' : S.EigencochainPointwiseEquation := by
  intro E _ _ n d l J V μ Q zQ x' G G' hy gc c1 c2
  have := d.lgF
  have := d.hf
  have := hy.haar
  have hQ := hy.qz
  have hae : ∀ᵐ a ∂d.g.μ, G a = G' a := c2.mono fun a h => h.symm
  have hm := fun j p => (TruncatedKernelOperator.lcc_hkP_of_isLevel d J V hy.lev (MvPolynomial.X (R := ℂ) (σ := V × Fin (n + 1)) (j, p)))
  refine ⟨c1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    refine gc.ne (ae_restrict_of_ae ?_)
    filter_upwards [c2] with a ha
    rw [← ha]
    exact funext (hc a)
  · intro γ hγ a
    funext p
    refine TruncatedKernelOperator.ev d.g.μ (f := fun a p => G' (γ * a) p) (g := G') (fun p => (c1 p).comp (continuous_const.mul continuous_id)) c1 ?_ a p
    filter_upwards [TruncatedKernelOperator.ae_lt d.g.μ c2 γ, gc.linv γ hγ, c2] with a h1 h2 h3 p
    rw [h1, h2, h3]
  · intro j
    refine TruncatedKernelOperator.ev d.g.μ ?_ (fun p => continuous_const.mul (c1 p)) ?_
    · intro p
      rcases j with ⟨v, k⟩ | i | ⟨i, h, k⟩
      · exact TruncatedKernelOperator.continuous_opFinF d (hm _ _) c1 p
      · exact TruncatedKernelOperator.continuous_placeKernelPointwise d μ i (hQ.1 i) c1 p
      · exact TruncatedKernelOperator.continuous_placeKernelPointwise d μ i (hQ.2.2.1 i h k) c1 p
    · have h1 : ∀ᵐ a ∂d.g.μ, ∀ p, PointwiseOperatorFamily d l J V μ Q zQ j G a p = PointwiseOperatorFamily d l J V μ Q zQ j G' a p := by
        rcases j with ⟨v, k⟩ | i | ⟨i, h, k⟩
        · exact TruncatedKernelOperator.opFinF_congr_ae d _ hae
        · exact TruncatedKernelOperator.placeKernelPointwise_congr_ae d μ i _ hae
        · exact TruncatedKernelOperator.placeKernelPointwise_congr_ae d μ i _ hae
      filter_upwards [h1, gc.eig j, c2] with a e1 e2 e3 p
      rw [← e1, e2, e3]
  · intro i g hg a p
    refine TruncatedKernelOperator.ev d.g.μ (f := fun a p => ∑ q, kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g (p i) q * G' (a * jP d i g) (Function.update p i q))
      (g := G') (fun p => continuous_finsetSum _ fun q _ => continuous_const.mul
        ((c1 _).comp (continuous_id.mul continuous_const))) c1 ?_ a p
    filter_upwards [TruncatedKernelOperator.ae_mul_right_of_ae d.g.μ c2 (jP d i g), gc.coK i g hg, c2] with a h1 h2 h3 p
    rw [h1, h3]
    exact h2 p
  · intro j hj a
    funext p
    refine TruncatedKernelOperator.ev d.g.μ (f := fun a p => G' (a * UnitaryBaseChange.Glob.j2 d.g ((e0 E (n + 1)).symm j)) p) (g := G')
      (fun p => (c1 p).comp (continuous_id.mul continuous_const)) c1 ?_ a p
    filter_upwards [TruncatedKernelOperator.ae_mul_right_of_ae d.g.μ c2 (UnitaryBaseChange.Glob.j2 d.g ((e0 E (n + 1)).symm j)), gc.jinv j hj, c2] with a h1 h2 h3 p
    rw [h1, h2, h3]
  · obtain ⟨N, i1, i2⟩ := gc.grow
    refine ⟨N, i1.congr (ae_restrict_of_ae ?_), fun φ f1 f2 f3 p => ?_⟩
    · filter_upwards [c2] with a ha
      rw [ha]
    · rw [← i2 φ f1 f2 f3 p]
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [c2] with a ha
      rw [ha]
end TwistedTraceFormula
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
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
attribute [local instance] ProductIntegratedOperator.lgC
namespace WeightedCountingBound
section gen
variable {W I : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Fintype I]
theorem fold_approx (K : I → W →L[ℂ] W) (x : I → ℂ) (l : List I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : W,
    ‖l.foldr (fun i y => K i y) v - (l.map x).prod • v‖ ≤ C * ∑ i, ‖K i v - x i • v‖ := by
  induction l with
  | nil => exact ⟨0, le_rfl, fun v => by simp⟩
  | cons i l ih =>
    obtain ⟨C, C0, h⟩ := ih
    refine ⟨‖K i‖ * C + ‖(l.map x).prod‖, by positivity, fun v => ?_⟩
    set F := l.foldr (fun i y => K i y) v with hF
    set P := (l.map x).prod with hP
    have e : l.foldr (fun i y => K i y) v = F := rfl
    have e1 : (i :: l).foldr (fun i y => K i y) v - ((i :: l).map x).prod • v =
        K i (F - P • v) + P • (K i v - x i • v) := by
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, e, ← hP, map_sub, map_smul, smul_sub, mul_smul]
      rw [smul_comm P (x i) v]
      abel
    have hs : ‖K i v - x i • v‖ ≤ ∑ j, ‖K j v - x j • v‖ :=
      Finset.single_le_sum (f := fun j => ‖K j v - x j • v‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    rw [e1]
    calc _ ≤ ‖K i (F - P • v)‖ + ‖P • (K i v - x i • v)‖ := norm_add_le _ _
      _ ≤ ‖K i‖ * ‖F - P • v‖ + ‖P‖ * ‖K i v - x i • v‖ := by
          gcongr
          · exact (K i).le_opNorm _
          · exact (norm_smul _ _).le
      _ ≤ ‖K i‖ * (C * ∑ j, ‖K j v - x j • v‖) + ‖P‖ * ∑ j, ‖K j v - x j • v‖ := by
          gcongr
          exact h v
      _ = _ := by ring
end gen
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
theorem prod_fold (Kq : (A0 E n).I → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (L : List (A0 E n).I) (c : GlobalCochainSpace d δ) :
    (L.map Kq).prod c = L.foldr (fun i y => Kq i y) c := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, ContinuousLinearMap.mul_apply, ih]
theorem fold_clm (μ : Measure (GC (n + 1))) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i))
    (Kq : (A0 E n).I → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (hKq : ∀ i c, Kq i c = placeKernelOperator d μ i (B i) c)
    (T : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (l : List (A0 E n).I) (c : GlobalCochainSpace d δ) :
    (l.foldr (fun i S => (Kq i).comp S) T) c = l.foldr (fun i y => placeKernelOperator d μ i (B i) y) (T c) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons, ContinuousLinearMap.comp_apply, ih, hKq]
theorem foldr_placeKernelOperator_eq (μ : Measure (GC (n + 1))) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i))
    (Kq : (A0 E n).I → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (hKq : ∀ i c, Kq i c = placeKernelOperator d μ i (B i) c)
    (l : List (A0 E n).I) (c : GlobalCochainSpace d δ) :
    l.foldr (fun i y => placeKernelOperator d μ i (B i) y) c = l.foldr (fun i y => Kq i y) c := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons, ih, hKq]
section lst
variable (μ : Measure (GC (n + 1)))
theorem fold_eqL (L : List (A0 E n).I) (hL : L.Nodup) (hm : ∀ i, i ∈ L) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i))
    (hi : ∀ i a b, Integrable (fun x => B i x a b) μ) (y : GlobalCochainSpace d δ) (p : IxC E n δ) :
    (L.foldr (fun i y => placeKernelOperator d μ i (B i) y) y) p =
      ∑ q : IxC E n δ, (L.map fun i => HilbertSchmidtConvolution.PlaceConvolutionOperator d μ i fun x => B i x (p i) (q i)).prod (y q) := by
  have := ProductIntegratedOperator.fold_ent (I := (A0 E n).I) (D := fun i => CochainIndex (n + 1) (δ i)) (V := (L2A d).E) (X := GlobalCochainSpace d δ)
    (fun i y => placeKernelOperator d μ i (B i) y) (fun c p => c p)
    (fun i a b => HilbertSchmidtConvolution.PlaceConvolutionOperator d μ i fun x => B i x a b)
    (fun i c p => HilbertSchmidtConvolution.ent d μ i (B i) (hi i) c p) y L hL p
  refine this.trans (Finset.sum_congr rfl fun q _ => ?_)
  exact if_pos fun j hj => absurd (hm j) hj
theorem list_eqL [SimpleTraceFormula.LG (A0 E n).ArchimedeanGLProduct] (L : List (A0 E n).I) (hL : L.Nodup) (hm : ∀ i, i ∈ L) (hμ : μ.IsHaarMeasure) :
    ∃ s : NNReal, ∀ g : (A0 E n).I → GC (n + 1) → ℂ, (∀ i, Continuous (g i)) →
    (∀ i, HasCompactSupport (g i)) → (L.map fun i => HilbertSchmidtConvolution.PlaceConvolutionOperator d μ i (g i)).prod =
      HilbertSchmidtConvolution.ArchimedeanConvolution d (fun x => ((s : ℝ) : ℂ) * ∏ i, g i (x i)) := by
  have := HilbertSchmidtConvolution.uhC μ
  have := d.hG
  exact HilbertSchmidtConvolution.op_sc μ L hL hm d.μG (HilbertSchmidtConvolution.P1 d)
end lst
set_option maxHeartbeats 1600000 in
theorem blocksL (μ : Measure (GC (n + 1))) (L : List (A0 E n).I) (hL : L.Nodup) (hm : ∀ i, i ∈ L)
    (hμ : μ.IsHaarMeasure) (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i))
    (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (hk : ∀ i, Ker (w i) (B i)) (hφ : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) :
    ∃ f : IxC E n δ → IxC E n δ → d.g.H → ℂ, (∀ p q, Continuous (f p q)) ∧ (∀ p q, HasCompactSupport (f p q)) ∧
      ∀ (A : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ), (∀ c, A c = L.foldr (fun i y => placeKernelOperator d μ i (B i) y) (opFin d δ φ c)) →
        ∀ c p, A c p = ∑ q, SimpleTraceFormula.Op (L2A d) d.g.μ (f p q) (c q) := by
  have := HilbertSchmidtConvolution.uhC μ
  have := d.lgH
  have := d.lgF
  have := d.hG
  have := d.hf
  obtain ⟨s, hs⟩ := list_eqL d μ L hL hm hμ
  have cφ : Continuous φ := hφ.1.continuous
  have iφ : Integrable φ d.μf := cφ.integrable_of_hasCompactSupport hφ.2
  obtain ⟨h, hh⟩ : ∃ h : IxC E n δ → IxC E n δ → (A0 E n).ArchimedeanGLProduct → ℂ, ∀ p q, h p q = fun x => ((s : ℝ) : ℂ) * ∏ i, B i (x i) (p i) (q i) :=
    ⟨_, fun _ _ => rfl⟩
  have cg : ∀ (p q : IxC E n δ) i, Continuous fun x => B i x (p i) (q i) := fun p q i => BumpSmoothing.ker_cont (hk i) _ _
  have sg : ∀ (p q : IxC E n δ) i, HasCompactSupport fun x => B i x (p i) (q i) := fun p q i =>
    (hk i).cs.comp_left (g := fun M : CochainMatrix (n + 1) (δ i) => M (p i) (q i)) rfl
  have ch : ∀ p q, Continuous (h p q) := fun p q => by
    rw [hh]; exact continuous_const.mul (HilbertSchmidtConvolution.prod_cont (cg p q))
  have sh : ∀ p q, HasCompactSupport (h p q) := fun p q => by
    rw [hh]; exact (HilbertSchmidtConvolution.prod_cs (sg p q)).mul_left
  refine ⟨fun p q => SimpleTraceFormula.TensorTestFunction.tp d.g.e (h p q) φ, fun p q => SimpleTraceFormula.TensorTestFunction.continuous_tensorTestFunction _ (ch p q) cφ, fun p q => SimpleTraceFormula.TensorTestFunction.hasCompactSupport_tensorTestFunction _ (sh p q) hφ.2,
    fun A hA c p => ?_⟩
  rw [hA c]
  refine (fold_eqL d μ L hL hm B (fun i => BumpSmoothing.ker_int μ (hk i)) (opFin d δ φ c) p).trans (Finset.sum_congr rfl fun q _ => ?_)
  refine HilbertSchmidtConvolution.ent_q d _ (h p q) ?_ φ ((ch p q).integrable_of_hasCompactSupport (sh p q)) iφ c q
  rw [hh]
  exact hs (fun i x => B i x (p i) (q i)) (cg p q) (sg p q)
set_option maxHeartbeats 1600000 in
theorem exists_convolution_block_eq_prod_kernels (μ : Measure (GC (n + 1))) (L : List (A0 E n).I) (hL : L.Nodup) (hm : ∀ i, i ∈ L)
    (hμ : μ.IsHaarMeasure) (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i))
    (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hk : ∀ i, Ker (w i) (B i))
    (Kq : (A0 E n).I → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (hKq : ∀ i c, Kq i c = placeKernelOperator d μ i (B i) c)
    (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (lc : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ φ) :
    ∃ (A : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (f : IxC E n δ → IxC E n δ → d.g.H → ℂ),
      (∀ p q, Continuous (f p q)) ∧ (∀ p q, HasCompactSupport (f p q)) ∧
      (∀ c p, A c p = ∑ q, SimpleTraceFormula.Op (L2A d) d.g.μ (f p q) (c q)) ∧
      ∀ c, opFin d δ φ c = c → A c = (L.map Kq).prod c := by
  obtain ⟨f, cf, sf, hf⟩ := blocksL d μ L hL hm hμ w B φ hk lc
  refine ⟨L.foldr (fun i S => (Kq i).comp S) (opFin d δ φ), f, cf, sf,
    hf _ (fun c => fold_clm d μ B Kq hKq _ _ c), fun c e => ?_⟩
  rw [fold_clm d μ B Kq hKq, e, foldr_placeKernelOperator_eq d μ B Kq hKq]
  exact (prod_fold d Kq L c).symm
theorem fix_J (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (hJ : TwistedTraceFormula.IsLevel J) (V : Finset (Pl E))
    (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (c : GlobalCochainSpace d δ) (hc : c ∈ LevelInvariantGlobalCochains d δ J) :
    opFin d δ (hkP d J V (MvPolynomial.C (1 : ℂ))) c = c := by
  ext1 p
  have hfx : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (S.CompactIdempotent.K1 J) (c p) := fun k hk => by
    have := hc (e0 E (n + 1) k) ((S.CompactIdempotent.mem_K1 J).1 hk) p
    simpa using this
  have h1 := S.CompactIdempotent.op_C d hJ hV 1 hfx
  rw [one_smul] at h1
  exact h1
end WeightedCountingBound
end TwistedTraceFormula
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
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
attribute [local instance] ProductIntegratedOperator.lgC
namespace S
namespace EigenCochainInvariance
open E4 E5 E6 E8 RightTranslationOnDomain HeightPositivity PeriodicVectorFunctions
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
theorem heightWeight_pos₂ (M : ℕ) (y : d.g.H) : 0 < inverseHeightPowerWeight d M y := inv_pos.2 (pow_pos (ht_pos d y) M)
theorem wM_le_one (M : ℕ) (y : d.g.H) : inverseHeightPowerWeight d M y ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (ht_one d y))
theorem ht_m : Measurable (htG d) := by
  have h := C.FundamentalDomainFolding.measurable_polygonVector (E := E) (N := n + 1) C.deg1 C.deg2
  exact measurable_const.add (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp h)
theorem measurable_wM₂ (M : ℕ) : Measurable (inverseHeightPowerWeight d M) := ((ht_m d).pow_const M).inv
theorem wM_mul_left_invariant (M : ℕ) {γ : d.g.H} (hγ : γ ∈ d.g.Γ) (a : d.g.H) : inverseHeightPowerWeight d M (γ * a) = inverseHeightPowerWeight d M a := by
  simp only [inverseHeightPowerWeight, ht_gam d hγ a]
theorem exists_wM_le_mul_wM_mul_right (M : ℕ) (h : d.g.H) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y, inverseHeightPowerWeight d M y ≤ c * inverseHeightPowerWeight d M (y * h) ∧
    inverseHeightPowerWeight d M (y * h) ≤ c * inverseHeightPowerWeight d M y := by
  obtain ⟨c, h1, hc⟩ := ht_ratio d (isCompact_singleton (x := h))
  have c0 : 0 ≤ c := by linarith
  refine ⟨c ^ M, by positivity, fun y => ?_⟩
  obtain ⟨a, b⟩ := hc h rfl y
  have ya := ht_pos d y
  have yb := ht_pos d (y * h)
  have key : ∀ {s t : ℝ}, 0 < s → 0 < t → s ≤ c * t → (t ^ M)⁻¹ ≤ c ^ M * (s ^ M)⁻¹ := fun {s t} hs ht hst => by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hs M), inv_mul_le_iff₀ (pow_pos ht M), mul_comm (t ^ M), ← mul_pow]
    exact pow_le_pow_left₀ hs.le hst M
  exact ⟨key yb ya b, key ya yb a⟩
def PointwisePlaceOperator (i : (A0 E n).I) (g : GC (n + 1)) : CoefficientSpace (rI l) →L[ℂ] CoefficientSpace (rI l) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun k => ∑ q, kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g ((eI l).symm k i) q *
        v (eI l (Function.update ((eI l).symm k) i q))
      map_add' := fun a b => by
        ext k
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t a => by
        ext k
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring }
theorem Ak_apply_eI_eq_sum (i : (A0 E n).I) (g : GC (n + 1)) (v : CoefficientSpace (rI l)) (p) :
    PointwisePlaceOperator l i g v (eI l p) = ∑ q, kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g (p i) q * v (eI l (Function.update p i q)) := by
  simp [PointwisePlaceOperator]
theorem periodicExtension_kernel_fixed_ae {c : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))} (hc : c ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)))
    (i : (A0 E n).I) {g : GC (n + 1)} (hg : g ∈ (SymmetricComplexGL (n + 1)).K) :
    ∀ᵐ y ∂d.g.μ.restrict d.g.D, PointwisePlaceOperator l i g (E4.per d.g.Γ d.g.D (CochainToL2Isometry d l c : d.g.H → CoefficientSpace (rI l)) (y * jP d i g)) =
      (CochainToL2Isometry d l c : d.g.H → CoefficientSpace (rI l)) y :=
  ae_periodicExtension_mul_right_eq_of_fixed _ (eI l) d.g.hD c (jP d i g) (PointwisePlaceOperator l i g) (fun p q => kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g (p i) q)
    (fun p q => Function.update p i q) (fun v p => Ak_apply_eI_eq_sum l i g v p) (fun p => hc i g hg p)
theorem periodicExtension_level_fixed_ae {c : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))} (h : d.g.H) (hc : ∀ p, (L2A d).ρ h (c p) = c p) :
    ∀ᵐ y ∂d.g.μ.restrict d.g.D, ContinuousLinearMap.id ℂ (CoefficientSpace (rI l))
      (E4.per d.g.Γ d.g.D (CochainToL2Isometry d l c : d.g.H → CoefficientSpace (rI l)) (y * h)) = (CochainToL2Isometry d l c : d.g.H → CoefficientSpace (rI l)) y :=
  ae_periodicExtension_mul_right_eq_of_fixed _ (eI l) d.g.hD c h (ContinuousLinearMap.id ℂ (CoefficientSpace (rI l))) (Q := Unit) (fun p _ => 1) (fun p _ => p)
    (fun v p => by simp) (fun p => by
      simp only [Finset.univ_unique, Finset.sum_singleton, one_smul]
      exact hc p)
theorem ae_translate_fixed (M : ℕ) {G : d.g.H → CoefficientSpace (rI l)} (hGm : AEStronglyMeasurable G d.g.μ)
    (hGp : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a) (hfin : ∫⁻ y in d.g.D, ‖inverseHeightPowerWeight d M y • G y‖ₑ ^ 2 ∂d.g.μ ≠ ⊤)
    (A : CoefficientSpace (rI l) →L[ℂ] CoefficientSpace (rI l)) (h : d.g.H) (𝒮 : Set (VectorValuedL2Domain d l))
    (hS : ∀ u ∈ 𝒮, ∀ᵐ y ∂d.g.μ.restrict d.g.D, A (E4.per d.g.Γ d.g.D (u : d.g.H → CoefficientSpace (rI l)) (y * h)) =
      (u : d.g.H → CoefficientSpace (rI l)) y)
    (horth : ∀ g : VectorValuedL2Domain d l, (∀ u ∈ 𝒮, ⟪u, g⟫_ℂ = 0) →
      MemLp (fun y => (inverseHeightPowerWeight d M y)⁻¹ • (g : d.g.H → CoefficientSpace (rI l)) y) 2 (d.g.μ.restrict d.g.D) →
      ∫ y in d.g.D, ⟪G y, (g : d.g.H → CoefficientSpace (rI l)) y⟫_ℂ ∂d.g.μ = 0) :
    ∀ᵐ y ∂d.g.μ, A (G (y * h)) = G y := by
  obtain ⟨c, hc, hr⟩ := exists_wM_le_mul_wM_mul_right d M h
  exact fix_lem d.g.hD (heightWeight_pos₂ d M) (wM_le_one d M) (measurable_wM₂ d M) (fun γ hγ a => wM_mul_left_invariant d M hγ a) hc h
    (fun y => (hr y).1) (fun y => (hr y).2) hGm hGp hfin A 𝒮 hS horth
end EigenCochainInvariance
end S
end TwistedTraceFormula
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
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
attribute [local instance] ProductIntegratedOperator.lgC
namespace S
namespace EigenCochainInvariance
open E4 E5 E6 E8 RightTranslationOnDomain HeightPositivity PeriodicVectorFunctions
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
theorem integral_cuspidal_mul_conj_eq_zero {c : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))}
    (hC : c ∈ (cuspidalCochains d (fun i => Fin (l.d i) × Fin (l.d i)))ᗮ)
    {φ : d.g.H → ℂ} (hφ : φ ∈ C2S d.g.Γ d.g.μ d.g.D ∅) (hcu : Cuspidal d.g.Γ d.g.𝒩 φ) (p) :
    ∫ y in d.g.D, φ y * conj ((CochainToL2Isometry d l c : d.g.H → CoefficientSpace (rI l)) y (eI l p)) ∂d.g.μ = 0 := by
  have e1 : ∫ y in d.g.D, φ y * conj ((CochainToL2Isometry d l c : d.g.H → CoefficientSpace (rI l)) y (eI l p)) ∂d.g.μ =
      ∫ y in d.g.D, φ y * conj (((c.ofLp p).1 : Lp ℂ 2 (d.g.μ.restrict d.g.D)) y) ∂d.g.μ := by
    refine integral_congr_ae ?_
    filter_upwards [VectorValuedFunctions.Phi_ae (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (eI l) c] with y h2
    have h3 : (CochainToL2Isometry d l c : d.g.H → CoefficientSpace (rI l)) y (eI l p) = ((c.ofLp p).1 : Lp ℂ 2 (d.g.μ.restrict d.g.D)) y := by
      have := congrArg (fun v : CoefficientSpace (rI l) => v (eI l p)) h2
      refine (?_ : (((VectorValuedFunctions.Phi (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) (eI l) c : Lp (CoefficientSpace (rI l)) 2 (d.g.μ.restrict d.g.D)) :
        d.g.H → CoefficientSpace (rI l)) y (eI l p)) = _)
      simpa [VectorValuedFunctions.vf] using this
    rw [h3]
  rw [e1]
  have e2 := inner_hilbertEmbedding (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) ⟨φ, hφ⟩ (c.ofLp p)
  refine e2.symm.trans ?_
  have hv : jH (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) ⟨φ, hφ⟩ ∈ cuspidalL2Submodule d :=
    subset_closure (Submodule.subset_span ⟨φ, hφ, hcu, rfl⟩)
  have hz : CuspidalProjection d (c.ofLp p) = 0 := (mem_orth d).1 hC p
  have hz2 : c.ofLp p ∈ (cuspidalL2Submodule d)ᗮ := by
    simpa only [CuspidalProjection, Submodule.starProjection_apply_eq_zero_iff] using hz
  exact inner_eq_zero_symm.1 ((Submodule.mem_orthogonal _ _).1 hz2 _ hv)
def CochainImageSet (𝒞 : Set (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))) : Set (VectorValuedL2Domain d l) := {u | ∃ c ∈ 𝒞, u = CochainToL2Isometry d l c}
def WeightedOrthogonality (M : ℕ) (𝒞 : Set (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))) (G : d.g.H → CoefficientSpace (rI l)) : Prop :=
  ∀ g : VectorValuedL2Domain d l, (∀ u ∈ CochainImageSet d l 𝒞, ⟪u, g⟫_ℂ = 0) →
    MemLp (fun y => (inverseHeightPowerWeight d M y)⁻¹ • (g : d.g.H → CoefficientSpace (rI l)) y) 2 (d.g.μ.restrict d.g.D) →
    ∫ y in d.g.D, ⟪G y, (g : d.g.H → CoefficientSpace (rI l)) y⟫_ℂ ∂d.g.μ = 0
theorem cusp_lem (M : ℕ) (𝒞 : Set (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))))
    (hC : ∀ c ∈ 𝒞, c ∈ (cuspidalCochains d (fun i => Fin (l.d i) × Fin (l.d i)))ᗮ) {G : d.g.H → CoefficientSpace (rI l)}
    (hor : WeightedOrthogonality d l M 𝒞 G) {φ : d.g.H → ℂ} (hφ : φ ∈ C2S d.g.Γ d.g.μ d.g.D ∅) (hcu : Cuspidal d.g.Γ d.g.𝒩 φ)
    (hint : Integrable (fun a => ‖φ a‖ ^ 2 * htG d a ^ (2 * M)) (d.g.μ.restrict d.g.D)) (p) :
    ∫ y in d.g.D, G y (eI l p) * conj (φ y) ∂d.g.μ = 0 := by
  have hC2 : φ ∈ SymplecticTransfer.C2 d.g.Γ ∅ d.g.μ d.g.D := hφ
  refine test_lem (heightWeight_pos₂ d M) (measurable_wM₂ d M) (eI l p) (CochainImageSet d l 𝒞) hor hC2.2.2.1 (hint.congr (ae_of_all _ fun y => ?_)) ?_
  · simp only [inverseHeightPowerWeight, inv_inv]
    rw [pow_mul']
  · rintro _ ⟨c, hc, rfl⟩
    exact integral_cuspidal_mul_conj_eq_zero d l (hC c hc) hφ hcu p
theorem grow_lem (M : ℕ) {G G0 : d.g.H → CoefficientSpace (rI l)} (e0 : G =ᵐ[d.g.μ] G0) (hGm : AEStronglyMeasurable G d.g.μ)
    (hfin : ∫⁻ y in d.g.D, ‖inverseHeightPowerWeight d M y • G y‖ₑ ^ 2 ∂d.g.μ ≠ ⊤) :
    Integrable (fun a => (∑ p, ‖cochainIndexedFunction l G0 a p‖ ^ 2) / htG d a ^ (2 * M)) (d.g.μ.restrict d.g.D) := by
  have hP : MemLp (fun y => inverseHeightPowerWeight d M y • G y) 2 (d.g.μ.restrict d.g.D) :=
    mem_fin ((measurable_wM₂ d M).aestronglyMeasurable.smul hGm).restrict hfin
  refine (hP.integrable_norm_pow two_ne_zero).congr ?_
  filter_upwards [ae_restrict_of_ae e0] with y hy
  have hp := ht_pos d y
  have e1 : ∑ p, ‖cochainIndexedFunction l G0 y p‖ ^ 2 = ‖G y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hy]
    exact (eI l).sum_comp fun k => ‖G0 y k‖ ^ 2
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (heightWeight_pos₂ d M y), inverseHeightPowerWeight, mul_pow, pow_mul']
  field_simp
theorem compact_equivariance_ae (M : ℕ) (𝒞 : Set (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))))
    (hC : ∀ c ∈ 𝒞, c ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i))) {G G0 : d.g.H → CoefficientSpace (rI l)}
    (hGm : AEStronglyMeasurable G d.g.μ) (hGp : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a)
    (hfin : ∫⁻ y in d.g.D, ‖inverseHeightPowerWeight d M y • G y‖ₑ ^ 2 ∂d.g.μ ≠ ⊤) (e0 : G =ᵐ[d.g.μ] G0) (hor : WeightedOrthogonality d l M 𝒞 G)
    (i : (A0 E n).I) {g : GC (n + 1)} (hg : g ∈ (SymmetricComplexGL (n + 1)).K) :
    ∀ᵐ a ∂d.g.μ, ∀ p, ∑ q, kA (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) g (p i) q * cochainIndexedFunction l G0 (a * jP d i g) (Function.update p i q) =
      cochainIndexedFunction l G0 a p := by
  have fx := ae_translate_fixed d l M hGm hGp hfin (PointwisePlaceOperator l i g) (jP d i g) (CochainImageSet d l 𝒞) (by
    rintro _ ⟨c, hc, rfl⟩
    exact periodicExtension_kernel_fixed_ae d l (hC c hc) i hg) hor
  have eR := (measurePreserving_mul_right d.g.μ (jP d i g)).quasiMeasurePreserving.ae e0
  filter_upwards [fx, e0, eR] with a h1 h2 h3 p
  have := congrArg (fun v : CoefficientSpace (rI l) => v (eI l p)) h1
  simp only [Ak_apply_eI_eq_sum] at this
  simpa only [cochainIndexedFunction, ← h2, ← h3] using this
theorem ae_unv_mul_right_eq (M : ℕ) (𝒞 : Set (GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i)))) (h : d.g.H)
    (hC : ∀ c ∈ 𝒞, ∀ p, (L2A d).ρ h (c p) = c p) {G G0 : d.g.H → CoefficientSpace (rI l)}
    (hGm : AEStronglyMeasurable G d.g.μ) (hGp : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a)
    (hfin : ∫⁻ y in d.g.D, ‖inverseHeightPowerWeight d M y • G y‖ₑ ^ 2 ∂d.g.μ ≠ ⊤) (e0 : G =ᵐ[d.g.μ] G0) (hor : WeightedOrthogonality d l M 𝒞 G) :
    ∀ᵐ a ∂d.g.μ, cochainIndexedFunction l G0 (a * h) = cochainIndexedFunction l G0 a := by
  have fx := ae_translate_fixed d l M hGm hGp hfin (ContinuousLinearMap.id ℂ _) h (CochainImageSet d l 𝒞) (by
    rintro _ ⟨c, hc, rfl⟩
    exact periodicExtension_level_fixed_ae d l h (hC c hc)) hor
  have eR := (measurePreserving_mul_right d.g.μ h).quasiMeasurePreserving.ae e0
  filter_upwards [fx, e0, eR] with a h1 h2 h3
  funext p
  simp only [ContinuousLinearMap.id_apply] at h1
  simp only [cochainIndexedFunction, ← h2, ← h3, h1]
end EigenCochainInvariance
end S
end TwistedTraceFormula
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
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
attribute [local instance] ProductIntegratedOperator.lgC
namespace S
namespace EigenCochainInvariance
open E4 E5 E6 E8 RightTranslationOnDomain HeightPositivity PeriodicVectorFunctions
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
variable {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {V : Finset (Pl E)} {μ : Measure (GC (n + 1))}
  {Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))}
  {zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))}
theorem fam_per {G : d.g.H → IxC E n (fun i => Fin (l.d i) × Fin (l.d i)) → ℂ}
    (hp : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a) (j) {γ : d.g.H} (hγ : γ ∈ d.g.Γ) (a p) :
    PointwiseOperatorFamily d l J V μ Q zQ j G (γ * a) p = PointwiseOperatorFamily d l J V μ Q zQ j G a p := by
  rcases j with j | i | t
  · simp only [PointwiseOperatorFamily, Sum.elim_inl, opFinF, mul_assoc, hp γ hγ]
  · simp only [PointwiseOperatorFamily, Sum.elim_inr, Sum.elim_inl, placeKernelPointwise, mul_assoc, hp γ hγ]
  · simp only [PointwiseOperatorFamily, Sum.elim_inr, placeKernelPointwise, mul_assoc, hp γ hγ]
theorem fam_ae [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] [SFinite d.μf] [SFinite μ]
    {G G' : d.g.H → IxC E n (fun i => Fin (l.d i) × Fin (l.d i)) → ℂ} (h : ∀ᵐ a ∂d.g.μ, G a = G' a) (j) :
    ∀ᵐ a ∂d.g.μ, ∀ p, PointwiseOperatorFamily d l J V μ Q zQ j G a p = PointwiseOperatorFamily d l J V μ Q zQ j G' a p := by
  rcases j with j | i | t
  · exact TruncatedKernelOperator.opFinF_congr_ae d _ h
  · exact TruncatedKernelOperator.placeKernelPointwise_congr_ae d μ _ _ h
  · exact TruncatedKernelOperator.placeKernelPointwise_congr_ae d μ _ _ h
theorem eig_ae {G : d.g.H → CoefficientSpace (rI l)} (hGp : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a) (j) (x : ℂ)
    (hE : T3 d l J V μ Q zQ j G =ᵐ[d.g.μ.restrict d.g.D] fun y => x • G y) :
    ∀ᵐ a ∂d.g.μ, ∀ p, PointwiseOperatorFamily d l J V μ Q zQ j (cochainIndexedFunction l G) a p = x * cochainIndexedFunction l G a p := by
  have z : ∀ᵐ y ∂d.g.μ.restrict d.g.D, ∀ p, PointwiseOperatorFamily d l J V μ Q zQ j (cochainIndexedFunction l G) y p = x * cochainIndexedFunction l G y p := by
    filter_upwards [hE] with y hy p
    have := congrArg (fun v : CoefficientSpace (rI l) => v (eI l p)) hy
    simpa [T3, cochainIndexedFunction] using this
  have hu : ∀ γ ∈ d.g.Γ, ∀ a, cochainIndexedFunction l G (γ * a) = cochainIndexedFunction l G a := fun γ hγ a => by
    funext p
    simp only [cochainIndexedFunction, hGp γ hγ]
  filter_upwards [ae_per' d.g.hD z] with a ⟨γ, _, hz, _⟩ p
  have := hz p
  rwa [fam_per d l hu j γ.2, hu γ γ.2] at this
theorem eig_lem [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] [SFinite d.μf] [SFinite μ] {G G0 : d.g.H → CoefficientSpace (rI l)}
    (e0 : G =ᵐ[d.g.μ] G0) (hGp : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a) (j) (x : ℂ)
    (hE : T3 d l J V μ Q zQ j G =ᵐ[d.g.μ.restrict d.g.D] fun y => x • G y) :
    ∀ᵐ a ∂d.g.μ, ∀ p, PointwiseOperatorFamily d l J V μ Q zQ j (cochainIndexedFunction l G0) a p = x * cochainIndexedFunction l G0 a p := by
  have eU : ∀ᵐ a ∂d.g.μ, cochainIndexedFunction l G a = cochainIndexedFunction l G0 a := by
    filter_upwards [e0] with a ha
    funext p
    simp only [cochainIndexedFunction, ha]
  filter_upwards [fam_ae (J := J) (V := V) (μ := μ) (Q := Q) (zQ := zQ) d l eU j, eig_ae d l hGp j x hE, eU] with a h1 h2 h3 p
  rw [← h1 p, h2 p, h3]
theorem meas_lem {G0 : d.g.H → CoefficientSpace (rI l)} (h : StronglyMeasurable G0) (p) : Measurable fun a => cochainIndexedFunction l G0 a p :=
  (EuclideanSpace.proj (𝕜 := ℂ) (eI l p)).continuous.measurable.comp h.measurable
theorem ne_lem {G G0 : d.g.H → CoefficientSpace (rI l)} (e0 : G =ᵐ[d.g.μ] G0) (hne : ¬ (G =ᵐ[d.g.μ.restrict d.g.D] 0)) :
    ¬ ∀ᵐ a ∂d.g.μ.restrict d.g.D, cochainIndexedFunction l G0 a = 0 := fun h => hne (by
  filter_upwards [h, ae_restrict_of_ae e0] with a h1 h2
  ext k
  have := congrFun h1 ((eI l).symm k)
  simpa [cochainIndexedFunction, h2] using this)
theorem ae_unv_mul_left_eq {G G0 : d.g.H → CoefficientSpace (rI l)} (e0 : G =ᵐ[d.g.μ] G0) (hGp : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a)
    {γ : d.g.H} (hγ : γ ∈ d.g.Γ) : ∀ᵐ a ∂d.g.μ, cochainIndexedFunction l G0 (γ * a) = cochainIndexedFunction l G0 a := by
  filter_upwards [e0, (measurePreserving_mul_left d.g.μ γ).quasiMeasurePreserving.ae e0] with a h1 h2
  funext p
  simp only [cochainIndexedFunction, ← h1, ← h2, hGp γ hγ]
theorem integral_mul_conj_eq_zero_of_ae_eq {G G0 : d.g.H → CoefficientSpace (rI l)} (e0 : G =ᵐ[d.g.μ] G0) {φ : d.g.H → ℂ} {p}
    (h : ∫ y in d.g.D, G y (eI l p) * conj (φ y) ∂d.g.μ = 0) :
    ∫ a in d.g.D, cochainIndexedFunction l G0 a p * conj (φ a) ∂d.g.μ = 0 := by
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae e0] with a ha
  simp only [cochainIndexedFunction, ha]
end EigenCochainInvariance
end S
theorem S.extG : S.EigencochainOfPeriodicEigenfunction := by
  intro E _ _ n d l μ hμ hU J hJ V hV hVJ Q zQ hq 𝒞 h𝒞 M x' G hGm hGp hne hfin hE horth
  have := d.lgF
  have := d.hf
  have := hμ
  have ho : S.EigenCochainInvariance.WeightedOrthogonality d l M (𝒞 : Set _) G := fun g hg hm => horth g (fun c hc => hg _ ⟨c, hc, rfl⟩) hm
  obtain ⟨G0, hG0, e0⟩ := id hGm
  exact ⟨S.cochainIndexedFunction l G0, S.EigenCochainInvariance.meas_lem d l hG0, S.EigenCochainInvariance.ne_lem d l e0 hne,
    fun γ hγ => S.EigenCochainInvariance.ae_unv_mul_left_eq d l e0 hGp hγ, fun j => S.EigenCochainInvariance.eig_lem d l e0 hGp j (x' j) (hE j),
    fun i g hg => S.EigenCochainInvariance.compact_equivariance_ae d l M (𝒞 : Set _) (fun c hc => ((h𝒞 c).1 hc).1) hGm hGp hfin e0 ho i hg,
    fun j hj => S.EigenCochainInvariance.ae_unv_mul_right_eq d l M (𝒞 : Set _) _ (fun c hc p => ((h𝒞 c).1 hc).2.1 j hj p) hGm hGp hfin e0 ho,
    ⟨2 * M, S.EigenCochainInvariance.grow_lem d l M e0 hGm hfin, fun φ hφ hcu hint p => S.EigenCochainInvariance.integral_mul_conj_eq_zero_of_ae_eq d l e0
      (S.EigenCochainInvariance.cusp_lem d l M (𝒞 : Set _) (fun c hc => ((h𝒞 c).1 hc).2.2) ho hφ hcu hint p)⟩⟩
end TwistedTraceFormula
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
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
namespace TruncatedKernelOperator
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem ht_ge (a : d.g.H) : 1 ≤ htG d a := by
  unfold htG
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => TwistedTraceFormula.C.LevelDataPolygons.qv_apply_nonneg TwistedTraceFormula.C.deg2 (N := n + 1) a i
  linarith
theorem ht_bd {K : Set d.g.H} (hC : IsCompact K) : ∃ B : ℝ, 1 ≤ B ∧ ∀ a ∈ K, htG d a ≤ B := by
  obtain ⟨Cb, h⟩ := TwistedTraceFormula.C.FiniteTestFunction₂.pol_bdd (E := E) (N := n + 1) TwistedTraceFormula.C.deg2 (by omega) hC
  have c0 : 0 ≤ ∑ i : Fin ((n + 1) / 2), 2 * |Cb| := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨1 + ∑ i : Fin ((n + 1) / 2), 2 * |Cb|, by linarith, fun a ha => ?_⟩
  unfold htG
  have : ∀ i : Fin ((n + 1) / 2), TwistedTraceFormula.C.halfPolygonVector TwistedTraceFormula.C.deg2 (N := n + 1) a i ≤ 2 * |Cb| := fun i => by
    have hi := i.2
    have h1 := h a ha (i + 1) (by omega)
    have h2 := h a ha (n + 1 - (i + 1)) (by omega)
    have := le_abs_self Cb
    unfold TwistedTraceFormula.C.halfPolygonVector
    linarith
  linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => this i]
theorem ht_meas : Measurable (htG d) := by
  have h := TwistedTraceFormula.C.FundamentalDomainFolding.measurable_polygonVector (E := E) (N := n + 1) TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2
  unfold htG
  exact measurable_const.add (Finset.measurable_sum _ fun i _ => (measurable_pi_iff.1 h) i)
theorem ht_inv {γ : d.g.H} (hγ : γ ∈ d.g.Γ) (a : d.g.H) : htG d (γ * a) = htG d a := by
  unfold htG
  rw [TwistedTraceFormula.C.EmptyLevelBound.polygonVector_lattice_mul TwistedTraceFormula.C.deg2 hγ a]
theorem locallyIntegrable_of_height_weighted {ι : Type} [Fintype ι] {G : d.g.H → ι → ℂ} (gm : ∀ p, Measurable fun a => G a p)
    (hinv : ∀ γ ∈ d.g.Γ, ∀ᵐ a ∂d.g.μ, G (γ * a) = G a) {N : ℕ}
    (hI : Integrable (fun a => (∑ p, ‖G a p‖ ^ 2) / htG d a ^ N) (d.g.μ.restrict d.g.D)) : IntegrableOnCompacts d.g.μ G := by
  intro K hC
  have fm : Measurable fun a => (∑ p, ‖G a p‖ ^ 2) / htG d a ^ N :=
    (Finset.measurable_sum _ fun p _ => ((gm p).norm.pow_const 2)).div ((ht_meas d).pow_const N)
  have hp : ∀ a, 0 < htG d a := fun a => lt_of_lt_of_le one_pos (ht_ge d a)
  have f0 : ∀ a, 0 ≤ (∑ p, ‖G a p‖ ^ 2) / htG d a ^ N := fun a =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (pow_pos (hp a) N).le
  have h1 : ∫⁻ a in K, ENNReal.ofReal ((∑ p, ‖G a p‖ ^ 2) / htG d a ^ N) ∂d.g.μ ≠ ⊤ := by
    refine fd_loc d.g.μ d.g.hD d.g.disc fm.ennreal_ofReal (fun γ hγ => ?_) hI.lintegral_lt_top.ne hC
    filter_upwards [hinv γ hγ] with a ha
    rw [ha, ht_inv d hγ]
  have h2 : IntegrableOn (fun a => (∑ p, ‖G a p‖ ^ 2) / htG d a ^ N) K d.g.μ :=
    ⟨fm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ f0)).2 h1.lt_top⟩
  obtain ⟨B, hB1, hB⟩ := ht_bd d hC
  have hB0 : 0 < B := by linarith
  have h3 : IntegrableOn (fun a => 1 + B ^ N * ((∑ p, ‖G a p‖ ^ 2) / htG d a ^ N)) K d.g.μ :=
    (integrableOn_const hC.measure_lt_top.ne).add (h2.const_mul _)
  refine h3.mono' (measurable_pi_iff.2 gm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hC.measurableSet] with a ha
  refine (pi_norm_le_iff_of_nonneg (add_nonneg zero_le_one (mul_nonneg (pow_pos hB0 N).le (f0 a)))).2 fun p => ?_
  have s1 : ‖G a p‖ ^ 2 ≤ ∑ q, ‖G a q‖ ^ 2 :=
    Finset.single_le_sum (f := fun q => ‖G a q‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ p)
  have s2 : ∑ q, ‖G a q‖ ^ 2 ≤ B ^ N * ((∑ p, ‖G a p‖ ^ 2) / htG d a ^ N) := by
    have e : B ^ N * ((∑ p, ‖G a p‖ ^ 2) / htG d a ^ N) = (B ^ N / htG d a ^ N) * ∑ p, ‖G a p‖ ^ 2 := by ring
    rw [e]
    refine le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => by positivity) ?_
    rw [one_le_div (pow_pos (hp a) N)]
    exact pow_le_pow_left₀ (hp a).le (hB a ha) N
  nlinarith [sq_nonneg (‖G a p‖ - 1), norm_nonneg (G a p)]
end TruncatedKernelOperator
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate NNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
attribute [local instance] ProductIntegratedOperator.lgC
namespace TruncatedKernelOperator
section gen
variable {X H ι : Type} [Fintype ι] [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [SigmaFinite ν] [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (μ : Measure H) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
theorem ch_ae_eq_prod_mul {G : H → ι → ℂ} : ∀ (r : ℕ) (t : Fin r → X → H) (L : Fin r → X → CoordinateContinuousEnd ι) (x : Fin r → ℂ), (∀ k, Measurable (t k)) →
    (∀ k, ∀ᵐ a ∂μ, ∀ p, opT ν (t k) (L k) G a p = x k * G a p) → ∀ {Ψ : H → ι → ℂ}, (∀ᵐ a ∂μ, ∀ p, Ψ a p = G a p) →
    ∀ᵐ a ∂μ, ∀ p, ch ν r t L Ψ a p = (∏ k, x k) * G a p
  | 0, t, L, x, ht, hk, Ψ, hΨ => by simpa [ch] using hΨ
  | r + 1, t, L, x, ht, hk, Ψ, hΨ => by
    have ih := ch_ae_eq_prod_mul r (Fin.tail t) (Fin.tail L) (Fin.tail x) (fun k => ht _) (fun k => hk _) hΨ
    have ih' : ∀ᵐ a ∂μ, ch ν r (Fin.tail t) (Fin.tail L) Ψ a = (∏ k, Fin.tail x k) • G a :=
      ih.mono fun a h => funext fun p => by simpa using h p
    filter_upwards [ae_ae μ ν (ht 0) ih', hk 0] with a h1 h2 p
    show ∫ y, L 0 y (ch ν r (Fin.tail t) (Fin.tail L) Ψ (a * t 0 y)) p ∂ν = _
    have e : ∫ y, L 0 y (ch ν r (Fin.tail t) (Fin.tail L) Ψ (a * t 0 y)) p ∂ν =
        ∫ y, (∏ k, Fin.tail x k) * L 0 y (G (a * t 0 y)) p ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [h1] with y hy
      rw [hy, map_smul]
      rfl
    rw [e, integral_const_mul]
    have h3 := h2 p
    unfold opT at h3
    rw [h3, Fin.prod_univ_succ]
    simp only [Fin.tail]
    ring
end gen
section lm
variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
def MultiIndexMatrixOperator (i : I) (M : Matrix (D i) (D i) ℂ) : CoordinateContinuousEnd (∀ i, D i) :=
  ContinuousLinearMap.pi fun p => ∑ q, M (p i) q • ContinuousLinearMap.proj (Function.update p i q)
theorem Lm_apply (i : I) (M : Matrix (D i) (D i) ℂ) (v) (p) :
    MultiIndexMatrixOperator i M v p = ∑ q, M (p i) q * v (Function.update p i q) := by
  simp [MultiIndexMatrixOperator, ContinuousLinearMap.sum_apply]
theorem Lm_zero (i : I) : MultiIndexMatrixOperator (D := D) i 0 = 0 := by
  ext v p
  simp [Lm_apply]
theorem Lm_cont {T : Type} [TopologicalSpace T] (i : I) {B : T → Matrix (D i) (D i) ℂ} (hB : ∀ P Q, Continuous fun x => B x P Q) :
    Continuous fun x => MultiIndexMatrixOperator i (B x) := by
  rw [continuous_clm_apply]
  intro v
  refine continuous_pi fun p => ?_
  simp only [Lm_apply]
  exact continuous_finsetSum _ fun q _ => (hB _ _).mul continuous_const
end lm
theorem haar_pi {I X : Type} [Fintype I] [Group X] [TopologicalSpace X] [MeasurableSpace X] [SimpleTraceFormula.LG X] {r : ℕ} (eI : Fin r ≃ I)
    (ν : Measure X) [ν.IsHaarMeasure] {mI : MeasurableSpace (I → X)} (hB : @BorelSpace (I → X) _ mI)
    (μG : @Measure (I → X) mI) (hμ : @Measure.IsHaarMeasure _ _ _ mI μG) :
    ∃ c : ℝ≥0, @Measure.map _ _ _ mI (Homeomorph.piCongrLeft (Y := fun _ : I => X) eI) (Measure.pi fun _ : Fin r => ν) = c • μG := by
  have h0 : @BorelSpace (I → X) _ MeasurableSpace.pi := Pi.borelSpace
  obtain rfl : mI = MeasurableSpace.pi := hB.measurable_eq.trans h0.measurable_eq.symm
  have h1 := (measurePreserving_piCongrLeft (fun _ : I => ν) eI).map_eq
  refine ⟨(Measure.pi fun _ : I => ν).haarScalarFactor μG, ?_⟩
  have h2 := Measure.isMulLeftInvariant_eq_smul (Measure.pi fun _ : I => ν) μG
  rw [← h2]
  exact h1
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
theorem map_phi [SimpleTraceFormula.LG (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))] (μ : Measure (GC (n + 1))) [μ.IsHaarMeasure] {r : ℕ} (eI : Fin r ≃ (A0 E n).I) :
    ∃ (φ : ((Fin r → GC (n + 1)) × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) ≃ₜ d.g.H) (c : ℝ≥0),
      (∀ z, φ z = d.g.e.symm (Homeomorph.piCongrLeft (Y := fun _ : (A0 E n).I => GC (n + 1)) eI z.1, z.2)) ∧
      Measure.map φ ((Measure.pi fun _ : Fin r => μ).prod d.μf) = c • d.g.μ := by
  have := d.lgH
  have := d.hG
  have := d.hf
  obtain ⟨c, hc⟩ := haar_pi eI μ (inferInstance : BorelSpace (A0 E n).ArchimedeanGLProduct) d.μG inferInstance
  refine ⟨((Homeomorph.piCongrLeft (Y := fun _ : (A0 E n).I => GC (n + 1)) eI).prodCongr (Homeomorph.refl _)).trans
    d.g.e.symm.toHomeomorph, c, fun z => rfl, ?_⟩
  have he : Measurable d.g.e.symm := d.g.e.symm.continuous.measurable
  have hρ : Measurable (Homeomorph.piCongrLeft (Y := fun _ : (A0 E n).I => GC (n + 1)) eI) :=
    (Homeomorph.piCongrLeft (Y := fun _ : (A0 E n).I => GC (n + 1)) eI).continuous.measurable
  have e1 : Measure.map (Prod.map (Homeomorph.piCongrLeft (Y := fun _ : (A0 E n).I => GC (n + 1)) eI) id)
      ((Measure.pi fun _ : Fin r => μ).prod d.μf) = (c : ENNReal) • (d.μG.prod d.μf) := by
    rw [← Measure.map_prod_map _ _ hρ measurable_id, hc, Measure.map_id]
    exact Measure.prod_smul_left _
  have e2 := Measure.map_map (μ := (Measure.pi fun _ : Fin r => μ).prod d.μf) he (hρ.prodMap measurable_id)
  refine e2.symm.trans ?_
  rw [e1, Measure.map_smul]
  rfl
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
def rho {I : Type} [DecidableEq I] {X : Type} [Group X] : ∀ r : ℕ, (Fin r → I) → (Fin r → X) → (I → X)
  | 0, _, _ => 1
  | r + 1, f, x => Pi.mulSingle (f 0) (x 0) * rho r (Fin.tail f) (Fin.tail x)
theorem rho_one {I : Type} [DecidableEq I] {X : Type} [Group X] : ∀ (r : ℕ) (f : Fin r → I) (x : Fin r → X) (i : I), (∀ k, f k ≠ i) → rho r f x i = 1
  | 0, _, _, _, _ => rfl
  | r + 1, f, x, i, h => by
    have h1 := rho_one r (Fin.tail f) (Fin.tail x) i fun k => h _
    simp [rho, h1, Pi.mulSingle_eq_of_ne (h 0).symm]
theorem rho_app {I : Type} [DecidableEq I] {X : Type} [Group X] : ∀ (r : ℕ) (f : Fin r → I) (x : Fin r → X), Function.Injective f → ∀ k, rho r f x (f k) = x k
  | 0, _, _, _, k => k.elim0
  | r + 1, f, x, hf, k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · have h1 := rho_one r (Fin.tail f) (Fin.tail x) (f 0) fun k h => by
        have := hf h
        exact (Fin.succ_ne_zero k) this
      simp [rho, h1]
    · have h1 := rho_app r (Fin.tail f) (Fin.tail x) (fun a b h => Fin.succ_injective _ (hf h)) j
      have h2 : f j.succ ≠ f 0 := fun h => Fin.succ_ne_zero j (hf h)
      simp only [rho, Pi.mul_apply, Pi.mulSingle_eq_of_ne h2, one_mul]
      exact h1
theorem mm_jP_eq_j1_rho : ∀ (r : ℕ) (f : Fin r → (A0 E n).I) (x : Fin r → GC (n + 1)),
    mm r (fun k => jP d (f k)) x = d.g.j1 (rho r f x)
  | 0, _, _ => (map_one _).symm
  | r + 1, f, x => by
    have h1 := mm_jP_eq_j1_rho r (Fin.tail f) (Fin.tail x)
    show jP d (f 0) (x 0) * mm r (fun k => jP d (Fin.tail f k)) (Fin.tail x) = _
    rw [h1]
    simp only [rho, map_mul]
    rfl
theorem phi_eq {r : ℕ} (eI : Fin r ≃ (A0 E n).I) (x : Fin r → GC (n + 1)) (y : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) :
    d.g.e.symm (Homeomorph.piCongrLeft (Y := fun _ : (A0 E n).I => GC (n + 1)) eI x, y) =
      mm r (fun k => jP d (eI k)) x * UnitaryBaseChange.Glob.j2 d.g y := by
  have h : Homeomorph.piCongrLeft (Y := fun _ : (A0 E n).I => GC (n + 1)) eI x = rho r eI x := by
    funext i
    obtain ⟨k, rfl⟩ := eI.surjective i
    rw [rho_app r eI x eI.injective k]
    exact Equiv.piCongrLeft_apply_apply (fun _ : (A0 E n).I => GC (n + 1)) eI x k
  rw [h, mm_jP_eq_j1_rho]
  show _ = d.g.e.symm _ * d.g.e.symm _
  rw [← map_mul]
  simp
end TruncatedKernelOperator
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate NNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
attribute [local instance] ProductIntegratedOperator.lgC
theorem S.regV2 : S.EigencochainPointwiseEquation := TruncatedKernelOperator.regV2'
theorem TruncatedKernelOperator.sf {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] (μ : Measure H) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] : SFinite μ :=
  inferInstance
theorem S.regV1 : S.RegV1 := by
  intro E _ _ n d l J V μ Q zQ x' G hy gc hx
  have := d.lgF
  have := d.hf
  have := hy.haar
  have := TruncatedKernelOperator.sf d.g.μ
  have hQ := hy.qz
  have hJ := hy.lev
  obtain ⟨N, i1, -⟩ := gc.grow
  have gm : Measurable G := measurable_pi_iff.2 gc.meas
  have li := TruncatedKernelOperator.locallyIntegrable_of_height_weighted d gc.meas gc.linv i1
  obtain ⟨r, eI⟩ : ∃ r, Nonempty (Fin r ≃ (A0 E n).I) := ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨eI⟩ := eI
  obtain ⟨φ, c, hφ, hmap⟩ := TruncatedKernelOperator.map_phi d μ eI
  let t : Fin r → GC (n + 1) → d.g.H := fun k => jP d (eI k)
  let L : Fin r → GC (n + 1) → TruncatedKernelOperator.CoordinateContinuousEnd (S.IxR l) := fun k x => TruncatedKernelOperator.MultiIndexMatrixOperator (eI k) (Q (eI k) x)
  have hL : ∀ k, Continuous (L k) := fun k => TruncatedKernelOperator.Lm_cont _ fun P R => BumpSmoothing.ker_cont (hQ.1 (eI k)) P R
  have hLc : ∀ k, HasCompactSupport (L k) := fun k => HasCompactSupport.intro (hQ.1 (eI k)).cs.isCompact fun x hx' => by
    have h0 : Q (eI k) x = 0 := image_eq_zero_of_notMem_tsupport hx'
    simp only [L, h0]
    exact TruncatedKernelOperator.Lm_zero _
  have ht : ∀ k, Measurable (t k) := fun k => (TruncatedKernelOperator.jPm d _).measurable
  have hu := TruncatedKernelOperator.lcc_eK_of_isLevel d J hJ
  let Lf : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → TruncatedKernelOperator.CoordinateContinuousEnd (S.IxR l) := fun y => S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J) y • (1 : TruncatedKernelOperator.CoordinateContinuousEnd (S.IxR l))
  have hLf : Continuous Lf := hu.1.continuous.smul continuous_const
  have hLfc : HasCompactSupport Lf := HasCompactSupport.intro hu.2.isCompact fun y hy' => by
    have h0 : S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J) y = 0 := image_eq_zero_of_notMem_tsupport hy'
    show S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J) y • (1 : TruncatedKernelOperator.CoordinateContinuousEnd (S.IxR l)) = 0
    rw [h0]
    exact zero_smul ℂ (1 : TruncatedKernelOperator.CoordinateContinuousEnd (S.IxR l))
  have htf : Measurable (UnitaryBaseChange.Glob.j2 d.g) := (TruncatedKernelOperator.j2c d).measurable
  have hΨm : Measurable (TruncatedKernelOperator.opT d.μf (UnitaryBaseChange.Glob.j2 d.g) Lf G) := by
    refine measurable_pi_iff.2 fun p => ?_
    have h1 : StronglyMeasurable fun z : d.g.H × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) => Lf z.2 (G (z.1 * UnitaryBaseChange.Glob.j2 d.g z.2)) p := by
      have h2 : StronglyMeasurable fun z : d.g.H × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) => Lf z.2 (G (z.1 * UnitaryBaseChange.Glob.j2 d.g z.2)) :=
        TruncatedKernelOperator.stronglyMeasurable_clm_apply (hLf.stronglyMeasurable.comp_measurable measurable_snd)
          (gm.comp (measurable_fst.mul (htf.comp measurable_snd))).stronglyMeasurable
      exact (continuous_apply p).comp_stronglyMeasurable h2
    exact (h1.integral_prod_right' (ν := d.μf)).measurable
  have hΨa : ∀ᵐ a ∂d.g.μ, ∀ p, TruncatedKernelOperator.opT d.μf (UnitaryBaseChange.Glob.j2 d.g) Lf G a p = G a p := by
    have key : ∀ᵐ a ∂d.g.μ, ∀ᵐ y ∂d.μf, y ∈ S.CompactIdempotent.K1 J → G (a * UnitaryBaseChange.Glob.j2 d.g y) = G a := by
      rw [Measure.ae_ae_comm]
      · refine ae_of_all _ fun y => ?_
        by_cases hyK : y ∈ S.CompactIdempotent.K1 J
        · have h1 := gc.jinv (e0 E (n + 1) y) ((S.CompactIdempotent.mem_K1 J).1 hyK)
          filter_upwards [h1] with a ha _
          simpa using ha
        · exact ae_of_all _ fun a h => absurd h hyK
      · have hK : MeasurableSet (S.CompactIdempotent.K1 J : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) := (S.CompactIdempotent.K1_open J hJ).measurableSet
        have e : {z : d.g.H × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) | z.2 ∈ S.CompactIdempotent.K1 J → G (z.1 * UnitaryBaseChange.Glob.j2 d.g z.2) = G z.1} =
            (Prod.snd ⁻¹' (S.CompactIdempotent.K1 J : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))))ᶜ ∪
              {z | G (z.1 * UnitaryBaseChange.Glob.j2 d.g z.2) = G z.1} := by
          ext z
          simp [imp_iff_not_or]
        rw [e]
        exact (measurable_snd hK).compl.union (measurableSet_eq_fun
          (gm.comp (measurable_fst.mul (htf.comp measurable_snd))) (gm.comp measurable_fst))
    filter_upwards [key] with a ha p
    show ∫ y, Lf y (G (a * UnitaryBaseChange.Glob.j2 d.g y)) p ∂d.μf = _
    have e : ∫ y, Lf y (G (a * UnitaryBaseChange.Glob.j2 d.g y)) p ∂d.μf = ∫ y, S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J) y * G a p ∂d.μf := by
      refine integral_congr_ae ?_
      filter_upwards [ha] with y hy'
      by_cases hyK : y ∈ S.CompactIdempotent.K1 J
      · rw [show Lf y (G (a * UnitaryBaseChange.Glob.j2 d.g y)) p = S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J) y * G (a * UnitaryBaseChange.Glob.j2 d.g y) p from rfl, hy' hyK]
      · rw [show Lf y (G (a * UnitaryBaseChange.Glob.j2 d.g y)) p = S.CompactIdempotent.eK d.μf (S.CompactIdempotent.K1 J) y * G (a * UnitaryBaseChange.Glob.j2 d.g y) p from rfl,
          S.CompactIdempotent.compactIdempotent_eq_zero_of_notMem d.μf hyK]
        simp
    rw [e, integral_mul_const, S.CompactIdempotent.integral_eK_eq_one d.μf (S.CompactIdempotent.K1_open J hJ) (S.CompactIdempotent.K1_compact J hJ), one_mul]
  have hk : ∀ k, ∀ᵐ a ∂d.g.μ, ∀ p, TruncatedKernelOperator.opT μ (t k) (L k) G a p = x' (Sum.inr (Sum.inl (eI k))) * G a p := by
    intro k
    filter_upwards [gc.eig (Sum.inr (Sum.inl (eI k)))] with a ha p
    refine Eq.trans ?_ (ha p)
    show _ = ∫ x, ∑ q : CochainIndex (n + 1) (Fin (l.d (eI k)) × Fin (l.d (eI k))), Q (eI k) x (p (eI k)) q * G (a * jP d (eI k) x) (Function.update p (eI k) q) ∂μ
    simp only [TruncatedKernelOperator.opT, L, TruncatedKernelOperator.Lm_apply, t]
  have hae := TruncatedKernelOperator.ch_ae_eq_prod_mul μ d.g.μ r t L (fun k => x' (Sum.inr (Sum.inl (eI k)))) ht hk hΨa
  have c0 : (∏ k, x' (Sum.inr (Sum.inl (eI k)))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hx _
  have hbc : Continuous fun z : (Fin r → GC (n + 1)) × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) => TruncatedKernelOperator.bb r L z.1 * ‖Lf z.2‖ :=
    ((TruncatedKernelOperator.continuous_norm_prod_bound r L hL).comp continuous_fst).mul (hLf.comp continuous_snd).norm
  have hS : IsCompact ((Set.univ.pi fun k => tsupport (L k)) ×ˢ tsupport Lf) :=
    (isCompact_univ_pi fun k => (hLc k).isCompact).prod hLfc.isCompact
  have hb0 : ∀ z ∉ ((Set.univ.pi fun k => tsupport (L k)) ×ˢ tsupport Lf), TruncatedKernelOperator.bb r L z.1 * ‖Lf z.2‖ = 0 := by
    intro z hz
    rw [Set.mem_prod, not_and_or] at hz
    rcases hz with hz | hz
    · simp only [Set.mem_pi, Set.mem_univ, true_imp_iff, not_forall] at hz
      obtain ⟨k, hk'⟩ := hz
      rw [TruncatedKernelOperator.norm_prod_bound_eq_zero r L z.1 k (image_eq_zero_of_notMem_tsupport hk'), zero_mul]
    · rw [show Lf z.2 = 0 from image_eq_zero_of_notMem_tsupport hz]
      simp
  have hbs : HasCompactSupport fun z : (Fin r → GC (n + 1)) × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) => TruncatedKernelOperator.bb r L z.1 * ‖Lf z.2‖ :=
    HasCompactSupport.intro hS hb0
  have hκc : Continuous fun z : (Fin r → GC (n + 1)) × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) => TruncatedKernelOperator.IteratedOperatorProduct r L z.1 * Lf z.2 :=
    ((TruncatedKernelOperator.continuous_Kp r L hL).comp continuous_fst).mul (hLf.comp continuous_snd)
  have hκs : HasCompactSupport fun z : (Fin r → GC (n + 1)) × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) => TruncatedKernelOperator.IteratedOperatorProduct r L z.1 * Lf z.2 :=
    HasCompactSupport.intro hS fun z hz => by
      have h1 : ‖TruncatedKernelOperator.IteratedOperatorProduct r L z.1 * Lf z.2‖ ≤ TruncatedKernelOperator.bb r L z.1 * ‖Lf z.2‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (TruncatedKernelOperator.norm_kernelProduct_le r L z.1) (norm_nonneg _))
      rw [hb0 z hz] at h1
      exact norm_le_zero_iff.1 h1
  have hφ' : ∀ z, φ z = TruncatedKernelOperator.mm r t z.1 * UnitaryBaseChange.Glob.j2 d.g z.2 := fun z => (hφ z).trans (TruncatedKernelOperator.phi_eq d eI z.1 z.2)
  have hch : ∀ a, TruncatedKernelOperator.ch μ r t L (TruncatedKernelOperator.opT d.μf (UnitaryBaseChange.Glob.j2 d.g) Lf G) a =
      ∫ z, (TruncatedKernelOperator.IteratedOperatorProduct r L z.1 * Lf z.2) (G (a * φ z)) ∂((Measure.pi fun _ : Fin r => μ).prod d.μf) := by
    intro a
    have h1 := TruncatedKernelOperator.int_Z gm li φ hmap hbc hbs a
    simp only [hφ'] at h1 ⊢
    exact TruncatedKernelOperator.ch2_eq μ d.μf r t L ht hL htf hLf gm hΨm a h1
  have hFc : Continuous (TruncatedKernelOperator.ch μ r t L (TruncatedKernelOperator.opT d.μf (UnitaryBaseChange.Glob.j2 d.g) Lf G)) := by
    have := TruncatedKernelOperator.cont_Z gm li φ hmap hκc hκs
    exact (congrArg Continuous (funext hch)).mpr this
  refine ⟨fun a => (∏ k, x' (Sum.inr (Sum.inl (eI k))))⁻¹ • TruncatedKernelOperator.ch μ r t L (TruncatedKernelOperator.opT d.μf (UnitaryBaseChange.Glob.j2 d.g) Lf G) a,
    fun p => ?_, ?_⟩
  · exact continuous_const.mul ((continuous_apply p).comp hFc)
  · filter_upwards [hae] with a ha
    funext p
    simp [ha p, c0]
end TwistedTraceFormula
end
end
section
open scoped NumberField Topology Classical Pointwise ENNReal Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula SimpleTraceFormula TwistedTraceFormula.HilbertSchmidtConvolution TwistedTraceFormula.C SymplecticTransfer EisensteinContinuation.N
attribute [local instance] complexPlaceLinearOrder
attribute [local instance] ProductIntegratedOperator.lgC
namespace WeightedCountingBound
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : UnitaryTraceFormula.LatticeDatumChoices E n)
theorem htG_meas : Measurable (S.htG d) := by
  have h := FundamentalDomainFolding.measurable_polygonVector (E := E) (N := n + 1) deg1 deg2
  exact measurable_const.add (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp h)
set_option synthInstance.maxHeartbeats 400000 in
theorem ker_int_d {r : ℕ} {f : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) → Fin r → Fin r → ℂ} {Sf : Set (AutomorphicRepresentationsGL.GA E (Fin (n + 1)))}
    (hS : IsCompact Sf) (hf0 : ∀ x, x ∉ Sf → f x = 0) (hfm : ∀ k l, Measurable fun x => f x k l)
    (hL : ∀ k l, ∫⁻ x, ‖f x k l‖ₑ ^ 2 ∂d.μ ≠ ⊤) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → Integrable (fun p : AutomorphicRepresentationsGL.GA E (Fin (n + 1)) × AutomorphicRepresentationsGL.GA E (Fin (n + 1)) =>
      ((S.htG d p.1 ^ M)⁻¹) ^ 2 * ∑ k, ∑ l, ‖a0 (Gam E (n + 1) (Real.log 2)) f p.1 p.2 k l‖ ^ 2)
      ((d.μ.restrict d.D).prod (d.μ.restrict d.D)) := by
  have := d.hS.lgA
  have := d.haar
  have := d.cnt
  have := d.g.uh
  have hdisc := d.hS.disc (Nat.succ_pos n) (Real.log 2) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  have hU : IsCompact (Sf * Sf⁻¹) := hS.mul hS.inv
  obtain ⟨M₀, hM⟩ := weighted_count_lintegral_ne_top d hU
  refine ⟨M₀, fun M h => ?_⟩
  exact ker_int (d.hD _) hdisc hU le_rfl hf0 hfm hL ((htG_meas d).pow_const M).inv (hM M h)
theorem L2_cc {H : Type} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H] [SecondCountableTopology H]
    {ν : Measure H} [IsFiniteMeasureOnCompacts ν] {g : H → ℂ} (cg : Continuous g) (sg : HasCompactSupport g) :
    ∫⁻ x, ‖g x‖ₑ ^ 2 ∂ν ≠ ⊤ := by
  have i2 : Integrable (fun x => g x * g x) ν :=
    (cg.mul cg).integrable_of_hasCompactSupport sg.mul_left
  have e : ∀ x, ‖g x‖ₑ ^ 2 = ‖g x * g x‖ₑ := fun x => by rw [enorm_mul, pow_two]
  simp only [e]
  exact i2.2.ne
end WeightedCountingBound
set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem S.productKernelHilbertSchmidt_holds : S.ProductKernelHilbertSchmidt := by
  intro E _ _ n d l μ hμ hUnr J hJ Q zQ hQ Kq hKq 𝒞 h𝒞
  have := d.hS.lgA
  have := d.haar
  have := d.cnt
  have := d.g.uh
  have hdisc := d.hS.disc (Nat.succ_pos n) (Real.log 2) UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos
  have hvol : d.μ d.D < ⊤ := (d.hS.fd (Nat.succ_pos _) _ UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂.two_pos d.μ d.haar).2 _ (d.hD _)
  have hfm' : IsFiniteMeasure (d.μ.restrict d.D) := ⟨by simpa using hvol⟩
  have lc := TruncatedKernelOperator.lcc_hkP_of_isLevel d J ∅ hJ (MvPolynomial.C (1 : ℂ))
  obtain ⟨A, f, cf, sf, hA, hfx⟩ := WeightedCountingBound.exists_convolution_block_eq_prod_kernels d μ Finset.univ.toList (Finset.nodup_toList _)
    (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) hμ _ Q hQ.1 Kq hKq _ lc
  have hS : IsCompact (⋃ t : IxC E n (fun i => Fin (l.d i) × Fin (l.d i)) × IxC E n (fun i => Fin (l.d i) × Fin (l.d i)), tsupport (f t.1 t.2)) := isCompact_iUnion fun t => sf t.1 t.2
  set e := S.eI l with he
  have hf0 : ∀ x, x ∉ (⋃ t : IxC E n (fun i => Fin (l.d i) × Fin (l.d i)) × IxC E n (fun i => Fin (l.d i) × Fin (l.d i)), tsupport (f t.1 t.2)) →
      WeightedCountingBound.fm e f x = 0 := fun x hx => by
    funext k m
    show f (e.symm k) (e.symm m) x = 0
    exact image_eq_zero_of_notMem_tsupport fun h => hx (Set.mem_iUnion.2 ⟨(e.symm k, e.symm m), h⟩)
  have hfm : ∀ k m, Measurable fun x => WeightedCountingBound.fm e f x k m := fun k m => (cf _ _).measurable
  have hL : ∀ k m, ∫⁻ x, ‖WeightedCountingBound.fm e f x k m‖ₑ ^ 2 ∂d.μ ≠ ⊤ := fun k m => WeightedCountingBound.L2_cc (cf _ _) (sf _ _)
  obtain ⟨M, hM⟩ := WeightedCountingBound.ker_int_d d hS hf0 hfm hL
  have hI := hM M le_rfl
  obtain ⟨c0, hc1, hc⟩ := S.HeightPositivity.ht_ratio d hS
  have c00 : 0 ≤ c0 := by linarith
  have hw : ∀ y, 0 < S.inverseHeightPowerWeight d M y := fun y => inv_pos.2 (pow_pos (S.HeightPositivity.ht_pos d y) _)
  have hwm : Measurable (S.inverseHeightPowerWeight d M) := ((WeightedCountingBound.htG_meas d).pow_const M).inv
  have hwp : ∀ γ ∈ d.g.Γ, ∀ a, S.inverseHeightPowerWeight d M (γ * a) = S.inverseHeightPowerWeight d M a := fun γ hγ a => by
    simp only [S.inverseHeightPowerWeight, S.HeightPositivity.ht_gam d hγ a]
  have hwr : ∀ z ∈ (⋃ t : IxC E n (fun i => Fin (l.d i) × Fin (l.d i)) × IxC E n (fun i => Fin (l.d i) × Fin (l.d i)), tsupport (f t.1 t.2)),
      ∀ y, S.inverseHeightPowerWeight d M y ≤ ((c0 ^ M).toNNReal : ℝ) * S.inverseHeightPowerWeight d M (y * z) := fun z hz y => by
    have h1 := (hc z hz y).2
    have p1 := S.HeightPositivity.ht_pos d y
    have p2 := S.HeightPositivity.ht_pos d (y * z)
    have h2 : S.htG d (y * z) ^ M ≤ c0 ^ M * S.htG d y ^ M := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ p2.le h1 M
    rw [Real.coe_toNNReal _ (pow_nonneg c00 M)]
    simp only [S.inverseHeightPowerWeight]
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos p2 M), inv_mul_le_iff₀ (pow_pos p1 M)]
    linarith
  obtain ⟨K0, T₀, k1, k2, k3, k4, k5⟩ := WeightedCountingBound.K0_full (cuspidalL2Space_closed_invariant (𝒩 := ∅) d.g.hD) e d.g.hD hdisc f cf sf A hA
    hw hwm hwp hwr
  have hPq : ∀ c ∈ 𝒞, S.PlaceOperatorProduct₂ d l Kq c = A c := fun c hc => by
    have h0 := hfx c (WeightedCountingBound.fix_J d J hJ ∅ (by simp) c ((h𝒞 c).1 hc).2.1)
    rw [h0]
    rfl
  refine ⟨M, K0, WeightedCountingBound.a0 d.g.Γ (WeightedCountingBound.fm e f), T₀, k1,
    WeightedCountingBound.a0_meas hdisc (hS.mul hS.inv) le_rfl hf0 hfm, hI, fun c hc => ?_, k3, fun c hc => ?_, k5⟩
  · rw [hPq c hc]
    exact k2 c
  · rw [hPq c hc]
    exact k4 c
end TwistedTraceFormula
end
end
