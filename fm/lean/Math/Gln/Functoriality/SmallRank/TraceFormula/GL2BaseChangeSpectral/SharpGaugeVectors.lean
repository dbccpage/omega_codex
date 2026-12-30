import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.PureTensorDivisibility
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.PolynomialBounds
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.ProductHaarIntegral
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.UniformBounds
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EqualRankDuality
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp RP CP)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ SmI LG)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal Fix PartialWhittakerCoefficient χb cb pW Adm lift rI)
open RankinSelbergTheory.S1 (rtO cvO)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SharpGaugeVectors
open DedekindConjecture (Pure tf RightConvolution₄ IsUnipotentEquivariant₂)
open DedekindConjecture.pureTensorSpan
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem hM_nonneg (g : CyclicBaseChange.I.Gc n) : 0 ≤ CyclicBaseChange.I.hM g := by unfold CyclicBaseChange.I.hM; positivity
theorem continuous_matrixHeight : Continuous (CyclicBaseChange.I.hM : CyclicBaseChange.I.Gc n → ℝ) := by
  unfold CyclicBaseChange.I.hM
  have c1 : ∀ i j, Continuous fun g : CyclicBaseChange.I.Gc n => g.val i j := fun i j =>
    Units.continuous_val.matrix_elem i j
  have c2 : ∀ i j, Continuous fun g : CyclicBaseChange.I.Gc n => (g⁻¹).val i j := fun i j => (c1 i j).comp continuous_inv
  exact (continuous_const.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (c1 i j).norm)).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (c2 i j).norm)
theorem prod_gauge_nonneg (ε : ℝ) (N : ℕ) (g : ArchimedeanGL₃ K n) : 0 ≤ ∏ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N (g.2 v) :=
  Finset.prod_nonneg fun _ _ => ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _
theorem prod_gauge_mul_le {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∃ (C₀ : ℝ) (r : ℕ), 0 ≤ C₀ ∧ ∀ g x : ArchimedeanGL₃ K n,
    ∏ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N ((g * x).2 v) ≤
      (∏ v : CP K, C₀ * CyclicBaseChange.I.hM (x.2 v) ^ r) * ∏ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N (g.2 v) := by
  obtain ⟨C, r, h⟩ := CyclicBaseChange.I.g2.1 n ε N hε.le
  refine ⟨|C|, r, abs_nonneg _, fun g x => ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun v _ => ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _) fun v _ => ?_
  refine (h (g.2 v) (x.2 v)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (hM_nonneg _) _))
    (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _)
theorem gd_rtO_of_gd {w : ArchimedeanGL₃ K n → ℂ} (h : Gd w) (x : ArchimedeanGL₃ K n) : Gd (rtO x w) := fun ε hε N => by
  obtain ⟨C₀, r, h0, hf⟩ := prod_gauge_mul_le (K := K) (n := n) hε N
  obtain ⟨C, hC⟩ := h ε hε N
  refine ⟨|C| * ∏ v : CP K, C₀ * CyclicBaseChange.I.hM (x.2 v) ^ r, fun g => ?_⟩
  show ‖w (g * x)‖ ≤ _
  calc ‖w (g * x)‖ ≤ C * ∏ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N ((g * x).2 v) := hC _
    _ ≤ |C| * ∏ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N ((g * x).2 v) := mul_le_mul_of_nonneg_right (le_abs_self _) (prod_gauge_nonneg _ _ _)
    _ ≤ |C| * ((∏ v : CP K, C₀ * CyclicBaseChange.I.hM (x.2 v) ^ r) * ∏ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N (g.2 v)) :=
      mul_le_mul_of_nonneg_left (hf g x) (abs_nonneg _)
    _ = _ := by ring
theorem sharpGauge_convolution {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {a : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra (RP K) (CP K) n → ℂ}
    (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) {w : ArchimedeanGL₃ K n → ℂ} (hw : Gd w) : Gd (cvO ν a w) := fun ε hε N => by
  have := (SimpleTraceFormula.soft K n).lgI
  obtain ⟨C₀, r, h0, hf⟩ := prod_gauge_mul_le (K := K) (n := n) hε N
  obtain ⟨C, hC⟩ := hw ε hε N
  have hBc : Continuous fun x : ArchimedeanGL₃ K n => ∏ v : CP K, C₀ * CyclicBaseChange.I.hM (x.2 v) ^ r :=
    continuous_finsetProd _ fun v _ => continuous_const.mul
      ((continuous_matrixHeight.comp ((continuous_apply v).comp continuous_snd)).pow r)
  obtain ⟨M, hM⟩ := (RankinSelbergTheory.S1.tcs t).isCompact.exists_bound_of_continuousOn hBc.continuousOn
  have ia : Integrable (fun x : ArchimedeanGL₃ K n => ‖a (rI x)‖) ν :=
    (RankinSelbergTheory.S1.tcc t).norm.integrable_of_hasCompactSupport (RankinSelbergTheory.S1.tcs t).norm
  refine ⟨(∫ x, ‖a (rI x)‖ ∂ν) * (|C| * M), fun g => ?_⟩
  set P := ∏ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N (g.2 v) with hP
  have P0 : 0 ≤ P := prod_gauge_nonneg _ _ _
  have key := norm_integral_le_of_norm_le (μ := ν) (f := fun x => a (rI x) * w (g * x))
    (ia.mul_const (|C| * M * P)) (.of_forall fun x => by
      by_cases hx : x ∈ tsupport fun x : ArchimedeanGL₃ K n => a (rI x)
      · rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖w (g * x)‖ ≤ C * ∏ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N ((g * x).2 v) := hC _
          _ ≤ |C| * ∏ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N ((g * x).2 v) := mul_le_mul_of_nonneg_right (le_abs_self _) (prod_gauge_nonneg _ _ _)
          _ ≤ |C| * ((∏ v : CP K, C₀ * CyclicBaseChange.I.hM (x.2 v) ^ r) * P) := mul_le_mul_of_nonneg_left (hf g x) (abs_nonneg _)
          _ ≤ |C| * (M * P) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM x hx)) P0) (abs_nonneg _)
          _ = |C| * M * P := by ring
      · have : a (rI x) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x : ArchimedeanGL₃ K n => a (rI x)) hx
        simp [this])
  rw [integral_mul_const] at key
  show ‖∫ x, a (rI x) * w (g * x) ∂ν‖ ≤ _
  exact key.trans_eq (by ring)
theorem pureG_rt_of_pureG {b} {π : Cusp K (Fin n)} {ψ} (h : IsPureWithGoodArchFactor b π ψ) (g : G K n) : IsPureWithGoodArchFactor b π (SymplecticTransfer.rt g ψ) :=
  let ⟨w, W, p, d⟩ := h
  ⟨_, _, pure_rightTranslate p g, gd_rtO_of_gd d _⟩
theorem pureG_lift_cvO_of_pureG {ν : Measure (ArchimedeanGL₃ K n)} [ν.IsHaarMeasure] {a : LocalHarmonicAnalysis.StrongMultiplicityOne₂.ArchimedeanMatrixAlgebra (RP K) (CP K) n → ℂ}
    (t : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).Test a) {b} {π : Cusp K (Fin n)} (hu : π.Unitary) {ψ} (h : IsPureWithGoodArchFactor b π ψ) :
    IsPureWithGoodArchFactor b π (RankinSelbergTheory.lift (cvO ν a) ψ) :=
  let ⟨w, W, p, d⟩ := h
  ⟨_, _, pure_archimedeanConv t hu p, sharpGauge_convolution t d⟩
theorem Rf_mem_span_pureG {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {π : Cusp K (Fin n)} (hu : π.Unitary) {b} {υ : ArchimedeanGL₃ K n → ℂ}
    {u : GF K n → ℂ} (hυ : SimpleTraceFormula.SmI υ) (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ u) {ψ} (h : IsPureWithGoodArchFactor b π ψ) :
    RightConvolution₄ μ (tf υ u) ψ ∈ Submodule.span ℂ {ψ | IsPureWithGoodArchFactor b π ψ} := by
  have hs := SimpleTraceFormula.soft K n
  have l1 : LG (ArchimedeanGL₃ K n) := hs.lgI
  let _ : MeasurableSpace (GF K n) := borel _
  have l2 : LG (GF K n) := hs.lgF
  obtain ⟨a, t, ea⟩ := test_of hυ
  let ν : Measure (ArchimedeanGL₃ K n) := Measure.haar
  let m : Measure (GF K n) := Measure.haar
  obtain ⟨w, W, p, d⟩ := id h
  exact integral_product_translate_mem_submodule ν m μ (hs.smoothInverse υ hυ).1 hυ.1 hf p.2.1.cont (fun y => RankinSelbergTheory.lift (cvO ν a) (SymplecticTransfer.rt ((1, y) : G K n) ψ))
    (fun y g => by
      rw [RankinSelbergTheory.S1.lift_convolution]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [SymplecticTransfer.rt, ea]
      rw [mul_assoc g, show (((x, 1) : G K n) * (1, y)) = (x, y) from Prod.ext (by simp) (by simp)])
    ((isLocallyConstant_rightTranslate p.2.1).comp (RankinSelbergTheory.lift (cvO ν a))) _
    fun y => Submodule.subset_span (pureG_lift_cvO_of_pureG t hu (pureG_rt_of_pureG h _))
theorem exists_pure_gauge_vector_ne_zero [IsTotallyComplex K] (hn : 0 < n) {π : Cusp K (Fin n)} (hu : π.Unitary) (ht : TmI π) (b) :
    ∃ φ, IsPureWithGoodArchFactor b π φ ∧ φ ≠ 0 := by
  obtain ⟨e, u, l, z, hI, hz⟩ := ht
  have sm : ∀ w, CyclicBaseChange.I.Sm 0 (CyclicBaseChange.I.rl (z w)) n := fun w => ⟨le_rfl, by norm_num, fun a ha => by
    simp [CyclicBaseChange.I.rl, ha, hz]⟩
  choose U hU hU0 using fun w => (CyclicBaseChange.I.irrAll b (CyclicBaseChange.I.rl (l w)) (CyclicBaseChange.I.rl (z w)) 0 n (sm w)).2.1
  have wh : ∀ w, ArchimedeanWhittakerTheory.GodementSections.WhittakerWithSharpGauge b 0 (U w).2 := fun w => (CyclicBaseChange.I.sb b _ _ 0 n (sm w) _ (hU w)).2.1
  have fac := CyclicBaseChange.I.linkAll K n π e u l z b 0 hn hu hI sm U hU
  obtain ⟨W, a, h1⟩ := RankinSelbergTheory.CuspidalMatrixCoefficients.ex_one (b := b) (π := π) fun v => by
    cases b
    · exact RankinSelbergTheory.C4.ψf v ▸ (RankinSelbergTheory.C4.gw RankinSelbergTheory.Main.facEx hn hu v).inv
    · exact RankinSelbergTheory.C4.ψt v ▸ RankinSelbergTheory.C4.gw RankinSelbergTheory.Main.facEx hn hu v
  obtain ⟨φ, m, s, e'⟩ := fac W a
  have wc : Continuous (CyclicBaseChange.I.prW fun w => (U w).2 : ArchimedeanGL₃ K n → ℂ) :=
    continuous_finsetProd _ fun v _ => (wh v).cont.comp ((continuous_apply v).comp continuous_snd)
  have gd : Gd (CyclicBaseChange.I.prW fun w => (U w).2 : ArchimedeanGL₃ K n → ℂ) := fun ε hε N => by
    choose C hC using fun w => (wh w).bd ε hε N
    refine ⟨∏ w, |C w|, fun g => ?_⟩
    rw [CyclicBaseChange.I.prW, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => ?_
    have := hC w (g.2 w)
    rw [zero_add] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _))
  refine ⟨φ, ⟨_, W, ⟨m, s, a, e', wc, CyclicBaseChange.I.OnePlacePolynomialBounds.unipotentEquivariant_prod_over_places fun v => (wh v).ne⟩, gd⟩, fun e0 => ?_⟩
  choose x hx using fun w => Function.ne_iff.1 (hU0 w)
  let g₀ : ArchimedeanGL₃ K n := (1, x)
  have := congrFun e' ((g₀, 1) : G K n)
  rw [RankinSelbergTheory.RankinSelbergArchimedeanGL2.pW_inl_of_apply_one _ h1, e0] at this
  have z0 : CyclicBaseChange.I.prW (fun w => (U w).2) g₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ => hx w
  exact z0 (by rw [← this]; simp [RankinSelbergTheory.PartialWhittakerCoefficient])
end CyclicBaseChange.E.S.SharpGaugeVectors
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicRepresentationsGL (Cusp RP CP)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsSmoothBoundedCuspidal Fix)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SharpGaugeVectors
open DedekindConjecture (tf RightConvolution₄)
open DedekindConjecture.pureTensorSpan
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem exists_fundamentalSet (hn : 0 < n) {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) : ∃ D, DedekindConjecture.IsHaarFundamentalDomainSetting 1 μ D := by
  obtain ⟨⟨D, hD⟩, -⟩ := (SimpleTraceFormula.soft K n).fd hn 1 one_pos μ hμ
  exact ⟨D, hn, one_pos, hμ, hD⟩
theorem core [IsTotallyComplex K] (hn : 0 < n) {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) {π : Cusp K (Fin n)}
    (hc : AutomorphicRepresentationsGL.Cen π.1 0) (hu : π.Unitary) (ht : TmI π) (b : Bool) {υ : ArchimedeanGL₃ K n → ℂ} {u : GF K n → ℂ} {φ₀ : G K n → ℂ}
    (hυ : SimpleTraceFormula.SmI υ) (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ u) (h0 : φ₀ ∈ π.1) : IsSharpGaugeLimit b π (RightConvolution₄ μ (tf υ u) φ₀) := by
  obtain ⟨D, s0⟩ := exists_fundamentalSet hn hμ
  have tr : SimpleTraceFormula.Triv 1 π := ⟨0, hc, by simp⟩
  obtain ⟨-, -, -, hD⟩ := id s0
  have hs := SimpleTraceFormula.soft K n
  have := hs.lgA
  have := hs.cnt 1
  have := hs.uhA μ hμ
  have br := SimpleTraceFormula.cuspidalSpectrumComparison_of_adelicGroupProperties SimpleTraceFormula.soft (SimpleTraceFormula.smoothedCuspFormsBounded_of_adelicGroupProperties SimpleTraceFormula.soft) K n 1 μ D hD hn one_pos
  have rep : SymplecticTransfer.CuspRep (SimpleTraceFormula.Gam K n 1) (SimpleTraceFormula.AdelicUnipotentRadicals K n) μ D π.1 := (br.1 _).2 ⟨π, rfl, tr⟩
  set P := Submodule.span ℂ {ψ | IsPureWithGoodArchFactor b π ψ} with hP
  have le : P ≤ π.1 := Submodule.span_le.2 fun ψ ⟨w, W, h, _⟩ => h.1
  have rP : SymplecticTransfer.IsRightInvariantSpace P := fun g f hf => by
    induction hf using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span (pureG_rt_of_pureG h g)
    | zero => exact P.zero_mem
    | add x y _ _ a b => exact P.add_mem a b
    | smul t x _ a => exact P.smul_mem t a
  have ne : P ≠ ⊥ := by
    obtain ⟨φ', h, z⟩ := exists_pure_gauge_vector_ne_zero hn hu ht b
    exact fun e => z ((Submodule.mem_bot ℂ).1 (e ▸ Submodule.subset_span h))
  have key : ∀ f ∈ P, Continuous f ∧ RightConvolution₄ μ (tf υ u) f ∈ P := fun f hf' => by
    induction hf' using Submodule.span_induction with
    | mem x h =>
      obtain ⟨w, W, p, d⟩ := id h
      exact ⟨p.2.1.cont, Rf_mem_span_pureG hμ hu hυ hf h⟩
    | zero =>
      have e : RightConvolution₄ μ (tf υ u) 0 = 0 := funext fun g => by simp [RightConvolution₄]
      exact ⟨continuous_const, by rw [e]; exact P.zero_mem⟩
    | add x y _ _ a b => exact ⟨a.1.add b.1, rightConvolution_add₂ hμ hυ hf a.1 b.1 ▸ P.add_mem a.2 b.2⟩
    | smul t x _ a =>
      refine ⟨a.1.const_smul t, ?_⟩
      have e : RightConvolution₄ μ (tf υ u) (t • x) = t • RightConvolution₄ μ (tf υ u) x := funext fun g => by
        simp only [RightConvolution₄, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, integral_const_mul]
      exact e ▸ P.smul_mem t a.2
  obtain ⟨U, Uo, hU⟩ := DedekindConjecture.smB K n 1 μ D υ u s0 hυ hf
  have m0 := DedekindConjecture.van.mem_C2 s0 tr h0
  obtain ⟨C', -, hC'⟩ := hU 0
  refine ⟨(hC' _ m0).1, U, Uo, (hC' _ m0).2.1, fun m ε hε => ?_⟩
  obtain ⟨C, C0, hC⟩ := hU m
  have cpos : 0 < C + 1 := by linarith
  obtain ⟨φ₁, m1, d⟩ := dense_of rep hD le rP ne h0 (div_pos hε cpos)
  have m1c := DedekindConjecture.van.mem_C2 s0 tr (le m1)
  have md := DedekindConjecture.van.mem_C2 s0 tr (sub_mem h0 (le m1))
  have cc := DedekindConjecture.van.continuous_hasCompactSupport_tensor hυ hf
  refine ⟨RightConvolution₄ μ (tf υ u) φ₁, (key _ m1).2, (hC _ m1c).1, (hC _ m1c).2.1, ?_⟩
  rw [← DedekindConjecture.van.Rf_sub_of_continuous hμ cc.1 cc.2 m0.1 m1c.1]
  have hb : C * DedekindConjecture.n2 μ D (φ₀ - φ₁) ≤ ε := by
    have d' : DedekindConjecture.n2 μ D (φ₀ - φ₁) ≤ ε / (C + 1) := d
    calc C * DedekindConjecture.n2 μ D (φ₀ - φ₁) ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left d' C0
      _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_right (by linarith) (div_pos hε cpos).le
      _ = ε := by field_simp
  exact fun i hi g => (((hC _ md).2.2) i hi g).trans hb
end CyclicBaseChange.E.S.SharpGaugeVectors
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
open AutomorphicRepresentationsGL (Cusp RP CP)
open RankinSelbergTheory (G ArchimedeanGL₃ GF iT adelicInvTranspose_mul adelicInvTranspose_adelicInvTranspose continuous_adelicInvTranspose adelicInvTranspose_inv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SharpGaugeVectors
open DedekindConjecture (tf RightConvolution₄)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def tI (x : ArchimedeanGL₃ K n) : ArchimedeanGL₃ K n := (iT ((x, 1) : G K n)).1
def tFn (y : GF K n) : GF K n := (iT ((1, y) : G K n)).2
theorem iT_mk_one_right (x : ArchimedeanGL₃ K n) : iT ((x, 1) : G K n) = (tI x, 1) := RankinSelbergTheory.L2.iT_inl_eq_inl x
theorem iT_mk_one_left (y : GF K n) : iT ((1, y) : G K n) = (1, tFn y) := RankinSelbergTheory.L2.iT_inr_eq_inr y
theorem iT_mk_eq_tI_tFn (x : ArchimedeanGL₃ K n) (y : GF K n) : iT ((x, y) : G K n) = (tI x, tFn y) := by
  have e : ((x, y) : G K n) = (x, 1) * (1, y) := Prod.ext (by simp) (by simp)
  rw [e, adelicInvTranspose_mul, iT_mk_one_right, iT_mk_one_left]
  exact Prod.ext (mul_one _) (one_mul _)
theorem archimedeanTranspose_involutive (x : ArchimedeanGL₃ K n) : tI (tI x) = x := by
  have := adelicInvTranspose_adelicInvTranspose ((x, 1) : G K n)
  rw [iT_mk_one_right, iT_mk_one_right] at this
  exact congrArg Prod.fst this
theorem tFn_tFn (y : GF K n) : tFn (tFn y) = y := by
  have := adelicInvTranspose_adelicInvTranspose ((1, y) : G K n)
  rw [iT_mk_one_left, iT_mk_one_left] at this
  exact congrArg Prod.snd this
theorem archimedeanTranspose_inv (x : ArchimedeanGL₃ K n) : tI x⁻¹ = (tI x)⁻¹ := by
  have := adelicInvTranspose_inv ((x, 1) : G K n)
  rw [iT_mk_one_right, show ((x, 1) : G K n)⁻¹ = (x⁻¹, 1) from Prod.ext rfl inv_one, iT_mk_one_right] at this
  exact congrArg Prod.fst this
theorem continuous_archimedeanTranspose : Continuous (tI : ArchimedeanGL₃ K n → ArchimedeanGL₃ K n) :=
  continuous_fst.comp (continuous_adelicInvTranspose.comp (continuous_id.prodMk continuous_const))
theorem tFn_cont : Continuous (tFn : GF K n → GF K n) :=
  continuous_snd.comp (continuous_adelicInvTranspose.comp (continuous_const.prodMk continuous_id))
def hF : GF K n ≃ₜ GF K n := ⟨⟨tFn, tFn, tFn_tFn, tFn_tFn⟩, tFn_cont, tFn_cont⟩
def hT : ArchimedeanGL₃ K n ≃ₜ ArchimedeanGL₃ K n :=
  have := (SimpleTraceFormula.soft K n).lgI
  ⟨⟨fun x => tI x⁻¹, fun x => (tI x)⁻¹, fun x => by simp [archimedeanTranspose_inv, archimedeanTranspose_involutive], fun x => by simp [← archimedeanTranspose_inv, archimedeanTranspose_involutive]⟩,
    continuous_archimedeanTranspose.comp continuous_inv, continuous_inv.comp continuous_archimedeanTranspose⟩
theorem smooth_comp_inverseTranspose {b : ArchimedeanGL₃ K n → ℂ} (hb : SimpleTraceFormula.SmI b) : SimpleTraceFormula.SmI fun x => b (tI x⁻¹) := by
  obtain ⟨h, Φ, dΦ, e⟩ := hb
  let L : ((RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ)) →ₗ[ℝ]
      ((RP K → Fin n → Fin n → ℝ) × (CP K → Fin n → Fin n → ℂ)) :=
    { toFun := fun M => (fun w i j => M.1 w j i, fun w i j => M.2 w j i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨h.comp_homeomorph hT, Φ ∘ L, dΦ.comp (LinearMap.toContinuousLinearMap L).contDiff, fun g => ?_⟩
  refine (e _).trans ?_
  show Φ _ = Φ _
  congr 1
theorem smooth_conj_comp_transpose {υ : ArchimedeanGL₃ K n → ℂ} (hυ : SimpleTraceFormula.SmI υ) : SimpleTraceFormula.SmI fun x => conj (υ (tI x)) := by
  have := smooth_comp_inverseTranspose ((SimpleTraceFormula.soft K n).smoothInverse υ hυ).2.1
  convert this using 3 with x
  rw [archimedeanTranspose_inv, inv_inv]
theorem locallyConstantCompact_conj_comp {u : GF K n → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ u) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun y => conj (u (tFn y)) :=
  DedekindConjecture.van.locallyConstantCompact_star (u := u ∘ tFn) ⟨hf.1.comp_continuous tFn_cont, hf.2.comp_homeomorph hF⟩
theorem star_rightConvolution_tensor {μ : Measure (G K n)} (hμ : μ.IsHaarMeasure) (υ : ArchimedeanGL₃ K n → ℂ) (u : GF K n → ℂ) (ψ : G K n → ℂ) :
    st (RightConvolution₄ μ (tf υ u) ψ) = RightConvolution₄ μ (tf (fun x => conj (υ (tI x))) fun y => conj (u (tFn y))) (st ψ) := by
  have em : MeasurableEmbedding (iT : G K n → G K n) := RankinSelbergTheory.L2.iTE.toHomeomorph.measurableEmbedding
  have e1 : ∀ F : G K n → ℂ, ∫ x, F x ∂μ = ∫ y, F (iT y) ∂μ := fun F => by
    conv_lhs => rw [← RankinSelbergTheory.L2.map_haar_inverseTranspose μ]
    exact em.integral_map F
  funext g
  show conj (∫ x, tf υ u x * ψ (iT g * x) ∂μ) = ∫ x, _ * conj (ψ (iT (g * x))) ∂μ
  rw [← integral_conj, e1]
  refine integral_congr_ae (.of_forall fun y => ?_)
  obtain ⟨x, z⟩ := y
  simp only [tf, iT_mk_eq_tI_tFn, adelicInvTranspose_mul, map_mul]
theorem st_mem {c : ℝ} {μ : Measure (G K n)} {D} (s0 : DedekindConjecture.IsHaarFundamentalDomainSetting c μ D) {π : Cusp K (Fin n)} (t : SimpleTraceFormula.Triv c π)
    (hu : π.Unitary) {φ₀ : G K n → ℂ} (h0 : φ₀ ∈ π.1) : st φ₀ ∈ π.1 := by
  have m := DedekindConjecture.van.mem_C2 s0 t h0
  have au : RankinSelbergTheory.Au (star φ₀) := ⟨Complex.continuous_conj.comp m.1, fun γ g => by
    show conj (φ₀ _) = conj (φ₀ g)
    rw [m.2.1 _ (Subgroup.mem_sup_left ⟨γ, rfl⟩) g]⟩
  obtain ⟨s, hs⟩ := π.2.1
  have := RankinSelbergTheory.EqualRankIntegral.comp_inverseTranspose_mem_dual (π.cen_dual hs) (DedekindConjecture.van.star_mem s0.1 hu h0) au
  rwa [AutomorphicRepresentationsGL.Cusp.dual_dual] at this
end CyclicBaseChange.E.S.SharpGaugeVectors
end
end
section
noncomputable section
namespace CyclicBaseChange.E.S
open SharpGaugeVectors
theorem sharpGaugeDensity_holds : SharpGaugeDensity := by
  rintro K _ _ n hn hK μ π b φ hμ hc hu ht ⟨υ, u, φ₀, hυ, hf, h0, rfl⟩
  obtain ⟨D, s0⟩ := exists_fundamentalSet hn hμ
  refine ⟨core hn hμ hc hu ht b hυ hf h0, ?_⟩
  rw [star_rightConvolution_tensor hμ]
  exact core hn hμ hc hu ht b (smooth_conj_comp_transpose hυ) (locallyConstantCompact_conj_comp hf) (st_mem s0 ⟨0, hc, by simp⟩ hu h0)
end CyclicBaseChange.E.S
end
end
