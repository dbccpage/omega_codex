import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.LatticeKernelExpansion
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.BadPairsStatement
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL)
open AutomorphicRepresentationsGL.Loc (cp)
open RankinSelbergTheory (G ArchimedeanGL₃ GF IsAdelicUnipotentInvariant IsRationalFundamentalDomain)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E.S
namespace LocalIntegrationFirst
theorem transfer {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {M : Measure Y} {T : Y → X}
    (hT : Measurable T) {F : X → ℂ} (hF : Measurable F) (hI : Integrable F m)
    (h : ∀ g : ℂ → ℝ≥0∞, Measurable g → ∫⁻ x, g (F x) ∂m = ∫⁻ y, g (F (T y)) ∂M) :
    Integrable (fun y => F (T y)) M ∧ ∫ x, F x ∂m = ∫ y, F (T y) ∂M := by
  have mFT : Measurable (F ∘ T) := hF.comp hT
  have E : m.map F = M.map (F ∘ T) := Measure.ext fun s hs => by
    have := h (s.indicator 1) (measurable_one.indicator hs)
    rw [Measure.map_apply hF hs, Measure.map_apply mFT hs, ← lintegral_indicator_one (hF hs),
      ← lintegral_indicator_one (mFT hs)]
    exact this
  have i1 : Integrable id (m.map F) := (integrable_map_measure aestronglyMeasurable_id hF.aemeasurable).2 hI
  have e1 : ∫ x, F x ∂m = ∫ z, id z ∂(m.map F) := (integral_map hF.aemeasurable aestronglyMeasurable_id).symm
  rw [E] at i1 e1
  exact ⟨(integrable_map_measure aestronglyMeasurable_id mFT.aemeasurable).1 i1,
    e1.trans (integral_map mFT.aemeasurable aestronglyMeasurable_id)⟩
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def τ (v : Pl K) (q : (G K n × G K n) × (GLv (Fin n) v × GLv (Fin n) v)) : G K n × G K n :=
  (q.1.1 * finitePlaceEmbeddingGL v q.2.1, q.1.2 * finitePlaceEmbeddingGL v q.2.2)
theorem τ_meas : Measurable (τ (n := n) v) := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgA
  have := sf.hasCompactOpenSubgroupBasis_local v
  have cj := LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (K := K) (n := n) v
  refine Continuous.measurable ?_
  exact ((continuous_fst.comp continuous_fst).mul (cj.comp (continuous_fst.comp continuous_snd))).prodMk
    ((continuous_snd.comp continuous_fst).mul (cj.comp (continuous_snd.comp continuous_snd)))
theorem two {μ : Measure (G K n)} {D : Set (G K n)} {Λ : Measure (G K n)} [SFinite Λ] [SFinite μ]
    (hΛ : ∀ f : G K n → ℝ≥0∞, Measurable f → IsAdelicUnipotentInvariant f → ∫⁻ g in D, f g ∂μ = ∫⁻ z, ∫⁻ p, f (z * finitePlaceEmbeddingGL v p) ∂mN n v ∂Λ)
    {f : G K n × G K n → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ y, IsAdelicUnipotentInvariant fun z => f (z, y)) (h2 : ∀ z, IsAdelicUnipotentInvariant fun y => f (z, y)) :
    ∫⁻ p, f p ∂(μ.restrict D).prod (μ.restrict D) = ∫⁻ q, f (τ v q) ∂(Λ.prod Λ).prod ((mN n v).prod (mN n v)) := by
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgA
  have := sf.hasCompactOpenSubgroupBasis_local v
  have := sN (v := v) (n := n)
  have cj := LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding (K := K) (n := n) v
  let g : G K n → ℝ≥0∞ := fun z => ∫⁻ y', ∫⁻ q, f (z, y' * finitePlaceEmbeddingGL v q) ∂mN n v ∂Λ
  have e1 : ∀ z, ∫⁻ y in D, f (z, y) ∂μ = g z := fun z =>
    hΛ _ (hf.comp (measurable_const.prodMk measurable_id)) (h2 z)
  have mg : Measurable g := by
    have : g = fun z => ∫⁻ y in D, f (z, y) ∂μ := funext fun z => (e1 z).symm
    rw [this]; exact hf.lintegral_prod_right'
  have ng : IsAdelicUnipotentInvariant g := fun u hu z => by
    rw [← e1, ← e1]; exact lintegral_congr fun y => h1 y u hu z
  have mτ : Measurable fun q => f (τ (n := n) v q) := hf.comp τ_meas
  rw [lintegral_prod _ hf.aemeasurable]
  simp only [e1]
  rw [hΛ g mg ng, lintegral_prod _ mτ.aemeasurable, lintegral_prod _ mτ.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun z => ?_
  have mΨ : Measurable fun t : GLv (Fin n) v × G K n => ∫⁻ q, f (z * finitePlaceEmbeddingGL v t.1, t.2 * finitePlaceEmbeddingGL v q) ∂mN n v := by
    refine Measurable.lintegral_prod_right' (f := fun q : (GLv (Fin n) v × G K n) × GLv (Fin n) v =>
      f (z * finitePlaceEmbeddingGL v q.1.1, q.1.2 * finitePlaceEmbeddingGL v q.2)) (hf.comp (Continuous.measurable ?_))
    exact (continuous_const.mul (cj.comp (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_snd.comp continuous_fst).mul (cj.comp continuous_snd))
  show ∫⁻ p, ∫⁻ y', ∫⁻ q, f (z * finitePlaceEmbeddingGL v p, y' * finitePlaceEmbeddingGL v q) ∂mN n v ∂Λ ∂mN n v = _
  rw [lintegral_lintegral_swap (f := fun p y' => ∫⁻ q, f (z * finitePlaceEmbeddingGL v p, y' * finitePlaceEmbeddingGL v q) ∂mN n v) mΨ.aemeasurable]
  refine lintegral_congr fun y => ?_
  have mb : Measurable fun b : GLv (Fin n) v × GLv (Fin n) v => f (τ v ((z, y), b)) :=
    mτ.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ mb.aemeasurable]
  rfl
end LocalIntegrationFirst
open LocalIntegrationFirst in
theorem fact : LocalIntegrationFirst₂ := by
  intro K _ _ n hn μ D v F hμ hD hc h1 h2 hI hz
  have sf := SimpleTraceFormula.soft K n
  have := sf.lgA
  have := sf.hasCompactOpenSubgroupBasis_local v
  have := sN (v := v) (n := n)
  obtain ⟨Λ, sΛ, aΛ, hΛ⟩ := dec hμ hD v
  have sμ : SFinite μ := inferInstance
  have mF : Measurable F := hc.measurable
  obtain ⟨i, e⟩ := transfer (τ_meas (n := n) (v := v)) mF hI (M := (Λ.prod Λ).prod ((mN n v).prod (mN n v)))
    fun g mg => two hΛ (f := fun p => g (F p)) (mg.comp mF) (fun y u hu z => congrArg g (h1 y u hu z))
      fun z u hu y => congrArg g (h2 z u hu y)
  rw [e, integral_prod _ i]
  have ae2 : ∀ᵐ a ∂Λ.prod Λ, cp v a.1.2 = 1 ∧ cp v a.2.2 = 1 :=
    (Measure.quasiMeasurePreserving_fst.ae aΛ).and (Measure.quasiMeasurePreserving_snd.ae aΛ)
  exact (integral_congr_ae (ae2.mono fun a ha => hz a.1 a.2 ha.1 ha.2)).trans (by simp)
end CyclicBaseChange.E.S
