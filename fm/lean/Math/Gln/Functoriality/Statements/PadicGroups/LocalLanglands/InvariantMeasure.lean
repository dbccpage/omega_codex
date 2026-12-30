import Gln.Functoriality.Statements.Statements.LocalLanglands.Consistency
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.InvariantMeasureUniqueness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
open NumberField IsDedekindDomain Matrix MeasureTheory Set Function LocalCorrespondence LocalCorrespondence.LF
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCorrespondence
namespace IwasawaInvariantMeasure
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.MirabolicRankinSelberg InvariantMeasureOpenOrbits
variable {x : LF} {m : ℕ}
theorem mem_upperUnipotentSubgroup_iff {u : x.G m} : u ∈ UpperUnipotentSubgroup x m ↔ UniT u := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem u hu =>
      intro i j hij
      rcases hij.eq_or_lt with e | e
      · rw [e, hu.2, Matrix.one_apply_eq]
      · rw [hu.1 e]; exact (Matrix.one_apply_ne e.ne').symm
    | one => exact UniT.one
    | mul a b _ _ ha hb => exact ha.mul hb
    | inv a _ ha => exact ha.inv
  · intro h
    exact Subgroup.subset_closure ⟨fun i j hij => by
      have : j ≤ i := le_of_lt hij
      rw [h i j this]; exact Matrix.one_apply_ne (ne_of_gt hij), fun i => by rw [h i i le_rfl, Matrix.one_apply_eq]⟩
theorem bG : BorelSpace (x.G m) := ⟨rfl⟩
theorem bQ : BorelSpace (x.G m ⧸ UpperUnipotentSubgroup x m) := ⟨rfl⟩
def pr (g : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m := ((g⁻¹ : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m)
theorem continuous_unipotentQuotient_proj : Continuous (pr : x.G m → _) :=
  continuous_quot_mk.comp continuous_inv
def yy (x : LF) {m : ℕ} (a : Fin m → ℤ) : x.G m ⧸ UpperUnipotentSubgroup x m := pr (tμ m x.v a)
abbrev Kx (x : LF) (m : ℕ) : Subgroup (x.G m) := IntegralGLSubgroup x.v (Fin m)
theorem proj_mem₂ (a : Fin m → ℤ) {k : x.G m} (hk : k ∈ Kx x m) : pr (tμ m x.v a * k) ∈ orb (Kx x m) (yy x a) :=
  ⟨⟨k⁻¹, inv_mem hk⟩, by simp [yy, pr, _root_.mul_inv_rev]⟩
theorem orb_open (a : Fin m → ℤ) : IsOpen (orb (Kx x m) (yy x a)) := by
  have e : orb (Kx x m) (yy x a) = (fun g : x.G m => (g : x.G m ⧸ UpperUnipotentSubgroup x m)) '' ((· * tμ m x.v a) ⁻¹' (Kx x m : Set (x.G m))) := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.1 * (tμ m x.v a)⁻¹, by simp, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨_, hg⟩, by simp [yy, pr]⟩
  rw [e]
  exact QuotientGroup.isOpenMap_coe _ (integralGLSubgroup_open.preimage (continuous_mul_const _))
theorem orb_disj : Pairwise (Disjoint on fun a : Fin m → ℤ => orb (Kx x m) (yy x a)) := by
  intro a b hab
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨k, rfl⟩ ⟨k', e⟩
  refine hab ?_
  have e2 : (((k'.1 * (tμ m x.v b)⁻¹ : x.G m)) : x.G m ⧸ UpperUnipotentSubgroup x m) = ((k.1 * (tμ m x.v a)⁻¹ : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m) := e
  have hu := mem_upperUnipotentSubgroup_iff.1 (QuotientGroup.eq.1 e2)
  refine iwasawa_unique hu UniT.one (one_mem _) (mul_mem (inv_mem k'.2) k.2 : k'.1⁻¹ * k.1 ∈ Kx x m) ?_
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one, one_mul]
theorem orb_cover (z : x.G m ⧸ UpperUnipotentSubgroup x m) : ∃ a, z ∈ orb (Kx x m) (yy x a) := by
  induction z using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨u, a, k, hk, hu, e⟩ := iwasawa_GL (g⁻¹)
    refine ⟨a, ⟨k⁻¹, inv_mem hk⟩, ?_⟩
    show (((k⁻¹ * (tμ m x.v a)⁻¹ : x.G m)) : x.G m ⧸ UpperUnipotentSubgroup x m) = g
    refine QuotientGroup.eq.2 (mem_upperUnipotentSubgroup_iff.2 ?_)
    have : (k⁻¹ * (tμ m x.v a)⁻¹)⁻¹ * g = u⁻¹ := by
      have : tμ m x.v a * k = u⁻¹ * g⁻¹ := by rw [e]; group
      simp only [_root_.mul_inv_rev, inv_inv]
      rw [this]; group
    rw [this]; exact hu.inv
theorem orb_trans (a : Fin m → ℤ) : ∃ g : x.G m, g • yy x 0 = yy x a := by
  refine ⟨(tμ m x.v a)⁻¹ * tμ m x.v 0, ?_⟩
  simp [yy, pr]
set_option synthInstance.maxHeartbeats 400000 in
theorem hP : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup x.v (Fin m)) Set.univ) := inferInstance
set_option synthInstance.maxHeartbeats 400000 in
theorem hH : (normalizedHaar (IntegralGLSubgroup x.v (Fin m)) Set.univ).IsHaarMeasure := inferInstance
def m0 (x : LF) (m : ℕ) : Measure (x.G m ⧸ UpperUnipotentSubgroup x m) := (mN m x.v).map fun g : x.G m => ((g⁻¹ : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m)
theorem measurable_unipotentQuotient_proj : Measurable (pr : x.G m → _) := by
  have := bG (x := x) (m := m); have := bQ (x := x) (m := m)
  exact continuous_unipotentQuotient_proj.measurable
theorem m0_apply {S : Set (x.G m ⧸ UpperUnipotentSubgroup x m)} (hS : MeasurableSet S) : m0 x m S = mN m x.v (pr ⁻¹' S) :=
  Measure.map_apply measurable_unipotentQuotient_proj hS
theorem invariantMeasure_eq_tsum_iwasawa {S : Set (x.G m)} (hS : MeasurableSet S) : mN m x.v S = ∑' a : Fin m → ℤ, ENNReal.ofReal (δnh x.v a ^ 2)⁻¹ *
    normalizedHaar (IntegralGLSubgroup x.v (Fin m)) Set.univ {k | tμ m x.v a * k.1 ∈ S} := by
  have hm : ∀ a : Fin m → ℤ, MeasurableSet {k : IntegralGLSubgroup x.v (Fin m) | tμ m x.v a * k.1 ∈ S} := fun a => mt a hS
  rw [← lintegral_indicator_one hS, lm _ (measurable_one.indicator hS)]
  refine tsum_congr fun a => ?_
  congr 1
  rw [← lintegral_indicator_one (hm a)]
  rfl
theorem m0_fin (a : Fin m → ℤ) : m0 x m (orb (Kx x m) (yy x a)) ≠ ∞ := by
  have := bQ (x := x) (m := m)
  have hO := (orb_open (x := x) a).measurableSet
  rw [m0_apply hO, invariantMeasure_eq_tsum_iwasawa (measurable_unipotentQuotient_proj hO), tsum_eq_single a]
  · have p := hP (x := x) (m := m)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · intro b hb
    have : {k : IntegralGLSubgroup x.v (Fin m) | tμ m x.v b * k.1 ∈ pr ⁻¹' orb (Kx x m) (yy x a)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk =>
        Set.disjoint_left.1 (orb_disj (x := x) hb) (proj_mem₂ b k.2) hk
    rw [this, measure_empty, mul_zero]
theorem m0_ne : m0 x m ≠ 0 := by
  have := bQ (x := x) (m := m)
  intro z
  have h := congrArg (fun ν : Measure _ => ν Set.univ) z
  simp only [Measure.coe_zero, Pi.zero_apply] at h
  rw [m0_apply MeasurableSet.univ, preimage_univ, invariantMeasure_eq_tsum_iwasawa MeasurableSet.univ, ENNReal.tsum_eq_zero] at h
  have := h 0
  have p := hP (x := x) (m := m)
  simp [LocalHarmonicAnalysis.Sph.δnh_zero] at this
theorem m0_cpt : IsFiniteMeasureOnCompacts (m0 x m) := ⟨fun C hC => by
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover _ (fun a => orb_open (x := x) a)
    (fun z _ => mem_iUnion.2 (orb_cover z))
  exact (measure_mono ht).trans_lt ((measure_biUnion_lt_top t.finite_toSet) fun a _ => (m0_fin a).lt_top)⟩
theorem m0_inv : SMulInvariantMeasure (x.G m) (x.G m ⧸ UpperUnipotentSubgroup x m) (m0 x m) := ⟨fun c s hs => by
  have := bQ (x := x) (m := m)
  have hc : Continuous fun z : x.G m ⧸ UpperUnipotentSubgroup x m => c • z := continuous_const_smul c
  have hs' := hc.measurable hs
  have g1 : ∀ S : Set (x.G m ⧸ UpperUnipotentSubgroup x m), MeasurableSet S →
      mN m x.v (pr ⁻¹' S) = ∫⁻ y, S.indicator (1 : x.G m ⧸ UpperUnipotentSubgroup x m → ℝ≥0∞) (pr y) ∂mN m x.v := fun S hS => by
    rw [← lintegral_indicator_one (measurable_unipotentQuotient_proj hS)]
    rfl
  have hN : ∀ u, UniT u → ∀ g : GG m x.v, s.indicator (1 : x.G m ⧸ UpperUnipotentSubgroup x m → ℝ≥0∞) (pr (u * g)) = s.indicator 1 (pr g) := fun u hu g => by
    have e : pr (u * g) = pr g := by
      refine QuotientGroup.eq.2 (mem_upperUnipotentSubgroup_iff.2 ?_)
      simpa [_root_.mul_inv_rev] using hu
    rw [e]
  have key := lintegral_mN_mul_right (v := x.v) (n := m) (f := fun y => s.indicator (1 : x.G m ⧸ UpperUnipotentSubgroup x m → ℝ≥0∞) (pr y))
    ((measurable_one.indicator hs).comp measurable_unipotentQuotient_proj) hN c⁻¹
  rw [m0_apply hs', m0_apply hs, g1 _ hs', g1 _ hs, ← key]
  refine lintegral_congr fun y => ?_
  have e : pr (y * c⁻¹) = c • pr y := by simp [pr, _root_.mul_inv_rev]
  show ((fun z => c • z) ⁻¹' s).indicator 1 (pr y) = s.indicator 1 (pr (y * c⁻¹))
  rw [e]
  by_cases h : c • pr y ∈ s <;> simp [Set.indicator, h]⟩
theorem kSC : SecondCountableTopology (Kx x m) := by
  have h1 : SecondCountableTopology (Fv x.F x.v) := inferInstance
  have h2 : SecondCountableTopology (GL (Fin m) (Fv x.F x.v)) := glSecondCountable
  exact secondCountable_subgroup _
theorem kCp : CompactSpace (Kx x m) := isCompact_iff_compactSpace.1 integralGLSubgroup_compact
theorem kB : BorelSpace (Kx x m) := by
  have := bG (x := x) (m := m)
  exact Subtype.borelSpace _
end IwasawaInvariantMeasure
open IwasawaInvariantMeasure
theorem isInvariantRadonMeasure_map_iwasawa (x : LF) (m : ℕ) : IsInvariantRadonMeasure ((LocalHarmonicAnalysis.MirabolicRankinSelberg.mN m x.v).map fun g : x.G m => ((g⁻¹ : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m)) :=
  ⟨m0_ne, m0_cpt, m0_inv⟩
set_option synthInstance.maxHeartbeats 400000 in
theorem invariantRadonMeasure_unique_up_to_scalar (x : LF) (m : ℕ) (μ μ' : Measure (x.G m ⧸ UpperUnipotentSubgroup x m)) : IsInvariantRadonMeasure μ → IsInvariantRadonMeasure μ' → ∃ c : NNReal, c ≠ 0 ∧ μ' = c • μ := by
  intro h h'
  have := bQ (x := x) (m := m)
  have := kSC (x := x) (m := m)
  have := kCp (x := x) (m := m)
  have := kB (x := x) (m := m)
  have := hP (x := x) (m := m)
  have := hH (x := x) (m := m)
  have i1 := h.2.2
  have i2 := h'.2.2
  exact InvariantMeasureOpenOrbits.uniq (Kx x m) (SymplecticTransfer.normalizedHaar (Kx x m) Set.univ) (yy x) 0 orb_open orb_disj orb_cover orb_trans μ μ' h.2.1 h'.2.1
    (fun g s hs => SMulInvariantMeasure.measure_preimage_smul g hs)
    (fun g s hs => SMulInvariantMeasure.measure_preimage_smul g hs) h.1 h'.1
def QuotientIntegralsProportional : Prop := ∀ x (D : Ms x) m, ∃ c : ℝ, 0 < c ∧ ∀ f : x.G m → ℂ, iwasawaIntegral₂ D f = c * AutomorphicRepresentationsGL.intN f
theorem invariant (h : QuotientIntegralsProportional) : Invariant := fun x m => ⟨⟨_, isInvariantRadonMeasure_map_iwasawa x m⟩, fun μ D hμ => by
  have := bQ (x := x) (m := m)
  obtain ⟨c, c0, hc⟩ := h x D m
  obtain ⟨d, d0, e⟩ := invariantRadonMeasure_unique_up_to_scalar x m _ μ (isInvariantRadonMeasure_map_iwasawa x m) hμ
  have dp : (0 : ℝ) < d := by exact_mod_cast pos_iff_ne_zero.2 d0
  refine ⟨c / d, div_pos c0 dp, fun F hF hI => ?_⟩
  have hI0 : Integrable F (m0 x m) := by
    have e' : μ = (d : ℝ≥0∞) • m0 x m := e
    rw [e'] at hI
    exact (integrable_smul_measure (by simpa using d0) ENNReal.coe_ne_top).1 hI
  have hcomp : Integrable (fun g : x.G m => F (pr g)) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN m x.v) :=
    (integrable_map_measure hF.aestronglyMeasurable measurable_unipotentQuotient_proj.aemeasurable).1 hI0
  have e1 := LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ hcomp (hF.comp continuous_unipotentQuotient_proj)
  have e2 : ∫ g, F (pr g) ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN m x.v = ∫ y, F y ∂m0 x m :=
    (integral_map measurable_unipotentQuotient_proj.aemeasurable hF.aestronglyMeasurable).symm
  have e3 : ∫ y, F y ∂μ = (d : ℂ) * ∫ y, F y ∂m0 x m := by
    have e' : μ = d • m0 x m := e
    rw [e', integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  have d0' : (d : ℂ) ≠ 0 := by exact_mod_cast d0
  have := hc fun g => F (pr g)
  show iwasawaIntegral₂ D (fun g => F (pr g)) = _
  rw [this, e1, e2, e3]
  push_cast
  field_simp⟩
open LocalFunctionalEquation in
theorem invariantMeasureStatement_holds : QuotientIntegralsProportional := fun x D m => by
  obtain ⟨c, c0, h⟩ := integral_dk_eq_mul_haarN D m
  refine ⟨c, by exact_mod_cast pos_iff_ne_zero.2 c0, fun f => ?_⟩
  unfold iwasawaIntegral₂ AutomorphicRepresentationsGL.intN
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [term D a f h, wt]
  ring
end LocalCorrespondence
end
