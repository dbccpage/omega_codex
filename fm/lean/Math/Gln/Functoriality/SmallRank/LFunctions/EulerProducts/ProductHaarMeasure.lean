import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FactorisationStatement
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.BochnerFactorisation
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
theorem prodHaar {α β : Type} [Group α] [TopologicalSpace α] [IsTopologicalGroup α] [LocallyCompactSpace α]
    [SecondCountableTopology α] [T2Space α] [MeasurableSpace α] [BorelSpace α] [Group β] [TopologicalSpace β]
    [IsTopologicalGroup β] [LocallyCompactSpace β] [SecondCountableTopology β] [T2Space β] [MeasurableSpace β]
    [BorelSpace β] [mX : MeasurableSpace (α × β)] (hX : mX = Prod.instMeasurableSpace)
    (μ : Measure (α × β)) [μ.IsHaarMeasure] (m1 : Measure α) [m1.IsHaarMeasure] (m2 : Measure β) [m2.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ Φ : α × β → ℝ≥0∞, Measurable Φ → ∫⁻ g, Φ g ∂μ = c * ∫⁻ x, ∫⁻ y, Φ (x, y) ∂m2 ∂m1 := by
  subst hX
  obtain ⟨c, hc, e⟩ := haar_eq_smul μ (m1.prod m2)
  exact ⟨c, hc, fun Φ hΦ => by rw [e, lintegral_smul_measure, lintegral_prod _ hΦ.aemeasurable]; rfl⟩
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem hI : (gMeas : MeasurableSpace (G K n)) = (@Prod.instMeasurableSpace (ArchimedeanGL₃ K n) (GF K n) _ _) :=
  (Prod.borelSpace (α := ArchimedeanGL₃ K n) (β := GF K n)).measurable_eq.symm
theorem exists_lintegral_haar_eq_mul_lintegral_lintegral (μ : Measure (G K n)) [μ.IsHaarMeasure] (m1 : Measure (ArchimedeanGL₃ K n)) [m1.IsHaarMeasure]
    (m2 : Measure (GF K n)) [m2.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ Φ : G K n → ℝ≥0∞, Measurable Φ →
      ∫⁻ g, Φ g ∂μ = c * ∫⁻ x, ∫⁻ y, Φ (x, y) ∂m2 ∂m1 :=
  prodHaar (mX := gMeas) hI μ m1 m2
theorem ind_prod (m1 : Measure (ArchimedeanGL₃ K n)) (m2 : Measure (GF K n)) [SFinite m2] {A : Set (ArchimedeanGL₃ K n)} {B : Set (GF K n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x, ∫⁻ z, A.indicator (1 : ArchimedeanGL₃ K n → ℝ≥0∞) x * B.indicator (1 : GF K n → ℝ≥0∞) z ∂m2 ∂m1 = m1 A * m2 B := by
  simp_rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB]
  rw [lintegral_mul_const _ (measurable_one.indicator hA), lintegral_indicator_one hA]
theorem finiteAdelicGL_haar_isMulRightInvariant (m2 : Measure (GF K n)) [m2.IsHaarMeasure] : m2.IsMulRightInvariant := by
  let μ : Measure (G K n) := Measure.haar
  have := _root_.RankinSelbergTheory.L2.haar_right μ
  let m1 : Measure (ArchimedeanGL₃ K n) := Measure.haar
  obtain ⟨A, hAc, hA1⟩ := exists_compact_mem_nhds (1 : ArchimedeanGL₃ K n)
  have A0 : m1 A ≠ 0 := ne_of_gt (lt_of_lt_of_le (isOpen_interior.measure_pos m1
    ⟨1, mem_interior_iff_mem_nhds.2 hA1⟩) (measure_mono interior_subset))
  have A1 : m1 A ≠ ⊤ := hAc.measure_lt_top.ne
  obtain ⟨c, hc, e⟩ := exists_lintegral_haar_eq_mul_lintegral_lintegral μ m1 m2
  refine ⟨fun y => Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply (measurable_mul_const y) hB]
  have mA := hAc.measurableSet
  have mB' : MeasurableSet ((· * y) ⁻¹' B) := measurable_mul_const y hB
  have f1 : Measurable fun g : G K n => A.indicator (1 : ArchimedeanGL₃ K n → ℝ≥0∞) g.1 * B.indicator (1 : GF K n → ℝ≥0∞) g.2 :=
    ((measurable_one.indicator mA).comp continuous_fst.measurable).mul
      ((measurable_one.indicator hB).comp continuous_snd.measurable)
  let y' : G K n := (1, y)
  have h1 := lintegral_mul_right_eq_self (μ := μ) (fun g : G K n => A.indicator (1 : ArchimedeanGL₃ K n → ℝ≥0∞) g.1 * B.indicator 1 g.2) y'
  rw [e _ f1, e (fun g : G K n => A.indicator (1 : ArchimedeanGL₃ K n → ℝ≥0∞) (g * y').1 * B.indicator 1 (g * y').2)
    (f1.comp (measurable_mul_const _))] at h1
  simp only [y', Prod.fst_mul, Prod.snd_mul, mul_one] at h1
  have h2 : ∀ z : GF K n, B.indicator (1 : GF K n → ℝ≥0∞) (z * y) = ((· * y) ⁻¹' B).indicator 1 z := fun z => rfl
  simp_rw [h2] at h1
  rw [ind_prod m1 m2 mA mB', ind_prod m1 m2 mA hB, ← mul_assoc, ← mul_assoc] at h1
  exact (ENNReal.mul_right_inj (mul_ne_zero (by simpa using hc) A0) (ENNReal.mul_ne_top (by simp) A1)).1 h1
end RankinSelbergTheory.Eu
end
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetTestFunction₂
section haar
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace W] [T2Space W] [MeasurableSpace W] [BorelSpace W]
def PullbackDensityMeasure (lam : Measure W) (v : G → W) (j : G → ℝ) : Measure G := (lam.comap v).withDensity fun g => ENNReal.ofReal (j g)
variable {lam : Measure W} {v : G → W} {j : G → ℝ}
theorem map_m (hv : IsOpenEmbedding v) {L : G → W → W} (Lm : ∀ A, Measurable (L A)) (hL : ∀ A g, L A (v g) = v (A * g))
    (hi : ∀ A w, L A⁻¹ (L A w) = w) (hJ : ∀ A, lam.map (L A) = ENNReal.ofReal (j A) • lam) (A : G) :
    (lam.comap v).map (A * ·) = ENNReal.ofReal (j A) • lam.comap v := by
  have he := hv.measurableEmbedding
  ext s hs
  rw [Measure.map_apply (measurable_const_mul A) hs, he.comap_apply, Measure.smul_apply, he.comap_apply, ← Measure.smul_apply,
    ← hJ A, Measure.map_apply (Lm A) (he.measurableSet_image.2 hs)]
  congr 1; ext w
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, hg, (hL A g).symm⟩
  · rintro ⟨g, hg, e⟩
    refine ⟨A⁻¹ * g, by simpa using hg, ?_⟩
    rw [← hL, e, hi]
theorem haar_of (hv : IsOpenEmbedding v) [lam.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts lam] (jc : Continuous j)
    (jp : ∀ g, 0 < j g) (jm : ∀ a b, j (a * b) = j a * j b) {L : G → W → W} (Lm : ∀ A, Measurable (L A))
    (hL : ∀ A g, L A (v g) = v (A * g)) (hi : ∀ A w, L A⁻¹ (L A w) = w)
    (hJ : ∀ A, lam.map (L A) = ENNReal.ofReal (j A) • lam) : (PullbackDensityMeasure lam v j).IsHaarMeasure := by
  have he := hv.measurableEmbedding
  have φm : Measurable fun g => ENNReal.ofReal (j g) := ENNReal.measurable_ofReal.comp jc.measurable
  have fin : IsFiniteMeasureOnCompacts (PullbackDensityMeasure lam v j) := ⟨fun C hC => by
    obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn jc.continuousOn
    rw [PullbackDensityMeasure, withDensity_apply _ hC.measurableSet]
    refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal B) measurable_const fun x hx =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB x hx))).trans_lt ?_
    rw [setLIntegral_const, he.comap_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hC.image hv.continuous).measure_lt_top⟩
  have inv : (PullbackDensityMeasure lam v j).IsMulLeftInvariant := ⟨fun A => by
    ext s hs
    have mA := measurable_const_mul A
    rw [Measure.map_apply mA hs, PullbackDensityMeasure, withDensity_apply _ hs, withDensity_apply _ (mA hs)]
    have c0 : ENNReal.ofReal (j A) ≠ 0 := by simpa using jp A
    have c1 : ENNReal.ofReal (j A) ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (ENNReal.mul_right_inj c0 c1).1 ?_
    have k := setLIntegral_map (μ := lam.comap v) hs φm mA
    rw [map_m hv Lm hL hi hJ A, Measure.restrict_smul, lintegral_smul_measure] at k
    have k2 : ∫⁻ x in (fun x => A * x) ⁻¹' s, ENNReal.ofReal (j (A * x)) ∂lam.comap v =
        ENNReal.ofReal (j A) * ∫⁻ x in (fun x => A * x) ⁻¹' s, ENNReal.ofReal (j x) ∂lam.comap v := by
      simp_rw [jm, ENNReal.ofReal_mul (jp A).le]; rw [lintegral_const_mul _ φm]
    rw [← k2, ← k]; rfl⟩
  have pos : (PullbackDensityMeasure lam v j).IsOpenPosMeasure := ⟨fun U hU hne h0 => by
    have h1 := (withDensity_apply_eq_zero φm).1 h0
    have e : {x | ENNReal.ofReal (j x) ≠ 0} ∩ U = U := by
      ext x; simpa using fun _ => jp x
    rw [e, he.comap_apply] at h1
    exact (hv.isOpenMap U hU).measure_ne_zero lam (hne.image v) h1⟩
  exact ⟨⟩
theorem map_Hm_eq_withDensity (hv : IsOpenEmbedding v) {R : W → ℝ} (Rm : Measurable R) (h1 : ∀ g, R (v g) = j g) (h0 : ∀ w ∉ range v, R w = 0)
    (jc : Continuous j) : (PullbackDensityMeasure lam v j).map v = lam.withDensity fun w => ENNReal.ofReal (R w) := by
  have he := hv.measurableEmbedding
  have Dm : Measurable fun w => ENNReal.ofReal (R w) := ENNReal.measurable_ofReal.comp Rm
  have φm : Measurable fun g => ENNReal.ofReal (j g) := ENNReal.measurable_ofReal.comp jc.measurable
  ext s hs
  rw [Measure.map_apply he.measurable hs, PullbackDensityMeasure, withDensity_apply _ (he.measurable hs), withDensity_apply _ hs]
  have e : (fun w => ENNReal.ofReal (R w)) = (range v).indicator fun w => ENNReal.ofReal (R w) := by
    ext w
    by_cases c : w ∈ range v
    · rw [indicator_of_mem c]
    · rw [indicator_of_notMem c, h0 w c]; simp
  rw [e, setLIntegral_indicator he.measurableSet_range, inter_comm, ← Measure.restrict_restrict hs, ← he.map_comap,
    setLIntegral_map hs Dm he.measurable]
  simp_rw [h1]
end haar
section core
variable {α β W : Type} [Group α] [TopologicalSpace α] [IsTopologicalGroup α] [LocallyCompactSpace α]
    [SecondCountableTopology α] [T2Space α] [MeasurableSpace α] [BorelSpace α] [Group β] [TopologicalSpace β]
    [IsTopologicalGroup β] [LocallyCompactSpace β] [SecondCountableTopology β] [T2Space β] [MeasurableSpace β]
    [BorelSpace β] [MeasurableSpace W]
theorem core [mX : MeasurableSpace (α × β)] (hX : mX = Prod.instMeasurableSpace) (mw : Measure W) [SFinite mw]
    {R : W → ℝ} (Rm : Measurable R) (R0 : ∀ p, 0 ≤ R p) {vI : α → W} (he : MeasurableEmbedding vI) {eI : W → α}
    (hl : ∀ a, eI (vI a) = a) (m1 : Measure α) [m1.IsHaarMeasure]
    (hmap : m1.map vI = mw.withDensity fun p => ENNReal.ofReal (R p)) (μ : Measure (α × β)) [μ.IsHaarMeasure]
    (μf : Measure β) [μf.IsHaarMeasure] : ∃ c : ℝ, 0 < c ∧ ∀ F : α × β → ℂ,
      (Integrable F μ ↔ Integrable (fun p : W × β => F (eI p.1, p.2) * (R p.1 : ℂ)) (mw.prod μf)) ∧
      ∫ g, F g ∂μ = c * ∫ p : W × β, F (eI p.1, p.2) * (R p.1 : ℂ) ∂(mw.prod μf) := by
  subst hX
  obtain ⟨c, hc, e⟩ := SymplecticTransfer.haar_eq_smul μ (m1.prod μf)
  refine ⟨c, by exact_mod_cast pos_iff_ne_zero.2 hc, fun F => ?_⟩
  have Dm : Measurable fun p => ENNReal.ofReal (R p) := ENNReal.measurable_ofReal.comp Rm
  have hE : MeasurableEmbedding (Prod.map vI (id : β → β)) := he.prodMap MeasurableEmbedding.id
  have hρ : (m1.prod μf).map (Prod.map vI id) = (mw.prod μf).withDensity fun p => ENNReal.ofReal (R p.1) := by
    have : SFinite (m1.map vI) := by rw [hmap]; infer_instance
    rw [← Measure.map_prod_map _ _ he.measurable measurable_id, hmap, Measure.map_id, prod_withDensity_left Dm]
  let Gf : W × β → ℂ := fun p => F (eI p.1, p.2)
  have g1 : Gf ∘ Prod.map vI id = F := funext fun x => by simp [Gf, hl]
  have Dm' : Measurable fun p : W × β => ENNReal.ofReal (R p.1) := Dm.comp measurable_fst
  have sm : (fun p : W × β => (ENNReal.ofReal (R p.1)).toReal • Gf p) = fun p => F (eI p.1, p.2) * (R p.1 : ℂ) := funext fun p => by
    rw [ENNReal.toReal_ofReal (R0 _), Complex.real_smul, mul_comm]
  constructor
  · have key : Integrable F (m1.prod μf) ↔ Integrable Gf ((m1.prod μf).map (Prod.map vI id)) := by
      rw [hE.integrable_map_iff, g1]
    rw [e, show (c • m1.prod μf) = (c : ℝ≥0∞) • m1.prod μf from rfl,
      integrable_smul_measure (by simpa using hc) ENNReal.coe_ne_top, key, hρ,
      integrable_withDensity_iff_integrable_smul' Dm' (.of_forall fun _ => ENNReal.ofReal_lt_top), sm]
  · rw [e, integral_smul_nnreal_measure]
    have k : ∫ g, F g ∂m1.prod μf = ∫ p, Gf p ∂(m1.prod μf).map (Prod.map vI id) := by
      rw [hE.integral_map]; exact congrArg _ g1.symm
    rw [k, hρ, integral_withDensity_eq_integral_toReal_smul Dm' (.of_forall fun _ => ENNReal.ofReal_lt_top), sm]
    simp [NNReal.smul_def]
end core
end RankinSelbergTheory.GodementJacquetTestFunction₂
end
end
section
open NumberField MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.FlathNumberField (jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (K n) in
abbrev AdelicUnipotent₂ : Subgroup (G K n) := (ArchUnipotent K n).prod (FiniteAdelicUnipotent K n)
theorem mem_UA_iff {g : G K n} : g ∈ AdelicUnipotent₂ K n ↔ IsArchimedeanUnitriangular g.1 ∧ UniT g.2 := by
  rw [Subgroup.mem_prod, _root_.RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff]; rfl
theorem isClosed_UA : IsClosed (AdelicUnipotent₂ K n : Set (G K n)) := by
  rw [show (AdelicUnipotent₂ K n : Set (G K n)) = (ArchUnipotent K n : Set (ArchimedeanGL₃ K n)) ×ˢ (FiniteAdelicUnipotent K n : Set (GF K n)) from rfl]
  exact _root_.RankinSelbergTheory.L1.isClosed_archimedeanUnipotent.prod isClosed_unitriangularGroup
instance locallyCompactSpace_adelicUnipotent : LocallyCompactSpace (AdelicUnipotent₂ K n) := locallyCompactSpace_closed_subgroup isClosed_UA
theorem uniT_jG_iff_mem_UA {g : G K n} : UniT (jG g) ↔ g ∈ AdelicUnipotent₂ K n := by
  rw [mem_UA_iff]
  constructor
  · intro h
    refine ⟨⟨fun w i j hij => ?_, fun w i j hij => ?_⟩, fun i j hij => ?_⟩
    · have := congrArg (fun x : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K => x.1.1 w) (h i j hij)
      rw [one_apply]; split_ifs with e <;> simpa [LocalHarmonicAnalysis.FlathNumberField.jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, one_apply, e] using this
    · have := congrArg (fun x : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K => x.1.2 w) (h i j hij)
      rw [one_apply]; split_ifs with e <;> simpa [LocalHarmonicAnalysis.FlathNumberField.jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, one_apply, e] using this
    · have := congrArg (fun x : LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K => x.2) (h i j hij)
      simpa [LocalHarmonicAnalysis.FlathNumberField.jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, one_apply, apply_ite] using this
  · rintro ⟨⟨h1, h2⟩, h3⟩ i j hij
    change (of fun a b => ((fun w => (g.1.1 w).val a b, fun w => (g.1.2 w).val a b), g.2.val a b)) i j = _
    simp only [of_apply, one_apply]
    rw [h3 i j hij, one_apply]
    have e1 := fun w => h1 w i j hij
    have e2 := fun w => h2 w i j hij
    simp only [one_apply] at e1 e2
    split_ifs <;> simp_all <;> exact ⟨rfl, rfl⟩
end RankinSelbergTheory.Eu
end
end
section
open NumberField MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular AdelicColumnRadical mem_adelicColumnRadical νV ColumnRadicalFundamentalDomain qV jH)
open LocalHarmonicAnalysis.FlathNumberField (jG φK adelicEmbedding_rational_eq_map)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem col_one {A : Type} [CommRing A] {u : GL (Fin n) A} : CellEstimates.MirabolicSeriesAndConstantTerms.Col 1 u ↔ UniT u := by
  refine ⟨fun h i j e => by rw [h i j (.inl e), one_apply]; simp [eq_comm], fun h i j hij => ?_⟩
  have : (j : ℕ) ≤ i := by rcases hij with h | h; exacts [h, by omega]
  rw [h i j this, one_apply]; simp [eq_comm]
theorem rat_uni {γ : GL (Fin n) K} : UniT (GeneralLinearGroup.map (φK K) γ) ↔ γ ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K := by
  constructor
  · intro h i j _ hij
    have := h i j hij
    change φK K (γ.val i j) = _ at this
    rw [one_apply] at this
    by_cases e : i = j
    · subst e; rw [if_pos rfl] at this ⊢; exact (φK K).injective (this.trans (map_one _).symm)
    · rw [if_neg e] at this; rw [if_neg (Ne.symm e)]; exact (φK K).injective (this.trans (map_zero _).symm)
  · intro h
    refine UniT.map (fun i j hij => ?_) _
    rw [h i j (Nat.zero_le _) hij, one_apply]; simp [eq_comm]
theorem ΓR_le : ΓR K n 0 ≤ AdelicUnipotent₂ K n := by
  rintro _ ⟨γ, hγ, rfl⟩
  exact uniT_jG_iff_mem_UA.1 (by rw [adelicEmbedding_rational_eq_map]; exact rat_uni.2 hγ)
theorem mem_G1_of_mem_UA {g : G K n} (h : g ∈ AdelicUnipotent₂ K n) : g ∈ G1 K (Fin n) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_UA_iff.1 h
  have e : adelicDet g = 1 := by
    refine Prod.ext (Prod.ext (funext fun w => Units.ext ?_) (funext fun w => Units.ext ?_)) (Units.ext ?_)
    · exact (h1 w).det
    · exact (h2 w).det
    · exact h3.det
  rw [AutomorphicRepresentationsGL.mem_normOneSubgroup, e]; simp [abI]
def φU : AdelicColumnRadical n K 1 ≃ₜ* AdelicUnipotent₂ K n where
  toFun u := ⟨u.1.1, uniT_jG_iff_mem_UA.1 (col_one.1 (mem_adelicColumnRadical.1 u.2))⟩
  invFun g := ⟨⟨g.1, mem_G1_of_mem_UA g.2⟩, mem_adelicColumnRadical.2 (col_one.2 (uniT_jG_iff_mem_UA.2 g.2))⟩
  left_inv u := rfl
  right_inv g := rfl
  map_mul' u v := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
theorem φU_Γ (u : AdelicColumnRadical n K 1) : u.1 ∈ Γ1 K (Fin n) ↔ (φU u).1 ∈ ΓR K n 0 := by
  rw [mem_Γ1]
  constructor
  · rintro ⟨γ, e⟩
    refine ⟨γ, rat_uni.1 ?_, e⟩
    rw [← adelicEmbedding_rational_eq_map, e]; exact col_one.1 (mem_adelicColumnRadical.1 u.2)
  · rintro ⟨γ, -, e⟩; exact ⟨γ, e⟩
theorem exists_fundamentalDomain_unipotent_mass_one : ∃ (ρ : Measure (AdelicUnipotent₂ K n)) (E : Set (AdelicUnipotent₂ K n)), ρ.IsHaarMeasure ∧
    IsFundamentalDomain ((ΓR K n 0).subgroupOf (AdelicUnipotent₂ K n)) E ρ ∧ ρ E = 1 := by
  have h := qV (F := K) (n := n) 1
  have := h.1
  let φ := φU (K := K) (n := n)
  refine ⟨(νV n K 1).map φ, φ '' ColumnRadicalFundamentalDomain n K 1, φ.isHaarMeasure_map _, ?_, ?_⟩
  · refine h.2.1.image_of_equiv φ.toEquiv
      (MeasurePreserving.symm φ.toHomeomorph.toMeasurableEquiv ⟨φ.measurable, rfl⟩).quasiMeasurePreserving
      ⟨fun γ => ⟨φ.symm γ.1, (φU_Γ _).2 (by rw [φ.apply_symm_apply]; exact γ.2)⟩,
        fun γ => ⟨φ γ.1, (φU_Γ _).1 γ.2⟩, fun γ => by simp, fun γ => by simp⟩ fun γ u => ?_
    change φ (φ.symm γ.1 * u) = γ.1 * φ u
    simp
  · exact (φ.toHomeomorph.measurableEmbedding.map_apply _ _).trans (by
      rw [show ⇑φ.toHomeomorph = ⇑φ from rfl, φ.injective.preimage_image, h.2.2.1])
end RankinSelbergTheory.Eu
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def ιU : (ArchUnipotent K n × FiniteAdelicUnipotent K n) ≃ₜ* AdelicUnipotent₂ K n where
  toFun p := ⟨(p.1.1, p.2.1), Subgroup.mem_prod.2 ⟨p.1.2, p.2.2⟩⟩
  invFun g := (⟨g.1.1, (Subgroup.mem_prod.1 g.2).1⟩, ⟨g.1.2, (Subgroup.mem_prod.1 g.2).2⟩)
  left_inv p := rfl
  right_inv g := rfl
  map_mul' p q := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
instance measurableConstSMul_rational_unipotent : MeasurableConstSMul ((ΓR K n 0).subgroupOf (AdelicUnipotent₂ K n)) (AdelicUnipotent₂ K n) :=
  ⟨fun γ => (continuous_const_mul (γ : AdelicUnipotent₂ K n)).measurable⟩
theorem smulInvariantMeasure_UA (ρ : Measure (AdelicUnipotent₂ K n)) [ρ.IsMulLeftInvariant] :
    SMulInvariantMeasure ((ΓR K n 0).subgroupOf (AdelicUnipotent₂ K n)) (AdelicUnipotent₂ K n) ρ :=
  ⟨fun γ s hs => measure_preimage_mul ρ (γ : AdelicUnipotent₂ K n) s⟩
theorem fdρ (l : Measure (ArchUnipotent K n)) [l.IsHaarMeasure] (νf : Measure (FiniteAdelicUnipotent K n)) [νf.IsHaarMeasure] :
    ∃ E : Set (AdelicUnipotent₂ K n), IsFundamentalDomain ((ΓR K n 0).subgroupOf (AdelicUnipotent₂ K n)) E ((l.prod νf).map ιU) ∧
      (l.prod νf).map ιU E ≠ 0 ∧ (l.prod νf).map ιU E ≠ ⊤ := by
  obtain ⟨ρ', E, h1, h2, h3⟩ := exists_fundamentalDomain_unipotent_mass_one (K := K) (n := n)
  have : MeasurableMul (ArchUnipotent K n) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  have : MeasurableMul (FiniteAdelicUnipotent K n) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  have : SFinite l := inferInstance
  have : SFinite νf := inferInstance
  have : ((l.prod νf).map ιU).IsHaarMeasure := ιU.isHaarMeasure_map _
  obtain ⟨a, ha, e⟩ := haar_eq_smul ((l.prod νf).map ιU) ρ'
  refine ⟨E, h2.mono (e ▸ Measure.smul_absolutelyContinuous), ?_, ?_⟩ <;> rw [e] <;> simp [h3, ha]
end RankinSelbergTheory.Eu
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def mfA (κ : Measure (Kf K (Fin n))) : Measure (GF K n) :=
  Measure.sum fun a : IwasawaCellIndex K n => dA a • κ.map (fun k => tA a * k.1)
theorem lintegral_mfA_eq_tsum (κ : Measure (Kf K (Fin n))) {h : GF K n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂mfA κ = ∑' a : IwasawaCellIndex K n, dA a * ∫⁻ k, h (tA a * k.1) ∂κ := by
  rw [mfA, lintegral_sum_measure]
  refine tsum_congr fun a => ?_
  have mk : Measurable fun k : Kf K (Fin n) => tA a * k.1 := (continuous_const.mul continuous_subtype_val).measurable
  rw [lintegral_smul_measure, lintegral_map hh mk, smul_eq_mul]
instance sFinite_finiteAdelicMeasure (κ : Measure (Kf K (Fin n))) [IsFiniteMeasure κ] : SFinite (mfA κ) := by
  rw [mfA]; infer_instance
theorem measurable_prod_of_measurable_adelicGL {Φ : G K n → ℝ≥0∞} (h : Measurable Φ) :
    @Measurable (ArchimedeanGL₃ K n × GF K n) ℝ≥0∞ Prod.instMeasurableSpace _ Φ := (hI (K := K) (n := n)) ▸ h
theorem lintegral_eq_lintegral_lintegral_unipotent_mul (μ : Measure (G K n)) (ν : Measure (ArchimedeanGL₃ K n)) [SFinite ν] (μi : Measure (ArchimedeanGL₃ K n))
    (l : Measure (ArchUnipotent K n)) [l.IsHaarMeasure]
    (hsecI : ∀ f : ArchimedeanGL₃ K n → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μi = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l ∂ν)
    (μf : Measure (GF K n)) [SFinite μf] (νf : Measure (FiniteAdelicUnipotent K n)) [νf.IsHaarMeasure]
    (κ : Measure (Kf K (Fin n))) [IsFiniteMeasure κ] (c0 c1 : ℝ≥0∞) (hc1 : c1 ≠ ⊤)
    (e0 : ∀ Φ : G K n → ℝ≥0∞, Measurable Φ → ∫⁻ g, Φ g ∂μ = c0 * ∫⁻ x, ∫⁻ y, Φ (x, y) ∂μf ∂μi)
    (e1 : ∀ φ : GF K n → ℝ≥0∞, Measurable φ →
      ∫⁻ g, φ g ∂μf = c1 * ∑' a : IwasawaCellIndex K n, dA a * ∫⁻ k, ∫⁻ x, φ (x.1 * tA a * k.1) ∂νf ∂κ)
    (Φ : G K n → ℝ≥0∞) (hΦ : Measurable Φ) :
    ∫⁻ g, Φ g ∂μ = ∫⁻ z, ∫⁻ u, Φ (u.1 * ((z.2, z.1) : G K n)) ∂((l.prod νf).map ιU)
      ∂((c0 * c1) • ((mfA κ).prod ν)) := by
  have hP := measurable_prod_of_measurable_adelicGL hΦ
  set H : ArchimedeanGL₃ K n → ArchUnipotent K n → GF K n → FiniteAdelicUnipotent K n → ℝ≥0∞ := fun x p y w => Φ (p.1 * x, w.1 * y) with hH
  have mH : Measurable fun q : ((GF K n × ArchimedeanGL₃ K n) × ArchUnipotent K n) × FiniteAdelicUnipotent K n => H q.1.1.2 q.1.2 q.1.1.1 q.2 :=
    hΦ.comp (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_fst.comp (continuous_fst.comp continuous_fst)))).measurable
  have m1 : Measurable fun q : (GF K n × ArchimedeanGL₃ K n) × ArchUnipotent K n => ∫⁻ w, H q.1.2 q.2 q.1.1 w ∂νf :=
    mH.lintegral_prod_right'
  have m2 : Measurable fun q : GF K n × ArchimedeanGL₃ K n => ∫⁻ p, ∫⁻ w, H q.2 p q.1 w ∂νf ∂l :=
    m1.lintegral_prod_right'
  have mY : ∀ x (p : ArchUnipotent K n), Measurable fun q : GF K n × FiniteAdelicUnipotent K n => H x p q.1 q.2 := fun x p =>
    hΦ.comp (continuous_const.prodMk ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).measurable
  have mYP : ∀ x, Measurable fun q : (GF K n × ArchUnipotent K n) × FiniteAdelicUnipotent K n => H x q.1.2 q.1.1 q.2 := fun x =>
    hΦ.comp (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul continuous_const).prodMk
      ((continuous_subtype_val.comp continuous_snd).mul (continuous_fst.comp continuous_fst))).measurable
  have L : ∫⁻ g, Φ g ∂μ = c0 * (c1 * ∫⁻ x, ∫⁻ p, ∫⁻ y, ∫⁻ w, H x p y w ∂νf ∂(mfA κ) ∂l ∂ν) := by
    rw [e0 Φ hΦ]
    congr 1
    have hg : Measurable fun x' : ArchimedeanGL₃ K n => ∫⁻ y', Φ (x', y') ∂μf := hP.lintegral_prod_right'
    rw [hsecI _ hg, ← lintegral_const_mul' _ _ hc1]
    refine lintegral_congr fun x => ?_
    rw [← lintegral_const_mul' _ _ hc1]
    refine lintegral_congr fun p => ?_
    have hφ : Measurable fun y' : GF K n => Φ (p.1 * x, y') :=
      hΦ.comp (continuous_const.prodMk continuous_id).measurable
    rw [e1 _ hφ, lintegral_mfA_eq_tsum κ (mY x p).lintegral_prod_right']
    congr 1
    refine tsum_congr fun a => ?_
    congr 1
    refine lintegral_congr fun k => lintegral_congr fun w => ?_
    simp only [hH, mul_assoc]
  have R : ∫⁻ z, ∫⁻ u, Φ (u.1 * ((z.2, z.1) : G K n)) ∂((l.prod νf).map ιU) ∂((c0 * c1) • ((mfA κ).prod ν)) =
      (c0 * c1) * ∫⁻ y, ∫⁻ x, ∫⁻ p, ∫⁻ w, H x p y w ∂νf ∂l ∂ν ∂(mfA κ) := by
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    have inner : ∀ z : GF K n × ArchimedeanGL₃ K n, ∫⁻ u, Φ (u.1 * ((z.2, z.1) : G K n)) ∂((l.prod νf).map ιU) =
        ∫⁻ p, ∫⁻ w, H z.2 p z.1 w ∂νf ∂l := fun z => by
      have mu : Measurable fun u : AdelicUnipotent₂ K n => Φ (u.1 * ((z.2, z.1) : G K n)) :=
        hΦ.comp ((continuous_subtype_val.mul continuous_const).measurable)
      have mι : Measurable (⇑(ιU : (ArchUnipotent K n × FiniteAdelicUnipotent K n) ≃ₜ* AdelicUnipotent₂ K n)) := ιU.continuous.measurable
      rw [lintegral_map mu mι, lintegral_prod (fun q : ArchUnipotent K n × FiniteAdelicUnipotent K n => Φ ((ιU q).1 * ((z.2, z.1) : G K n)))
        (mu.comp mι).aemeasurable]
      rfl
    simp_rw [inner]
    rw [lintegral_prod _ m2.aemeasurable]
  rw [L, R, lintegral_lintegral_swap (f := fun y x => ∫⁻ p, ∫⁻ w, H x p y w ∂νf ∂l) m2.aemeasurable, mul_assoc]
  congr 2
  refine lintegral_congr fun x => ?_
  exact (lintegral_lintegral_swap (μ := mfA κ) (ν := l) (f := fun y p => ∫⁻ w, H x p y w ∂νf)
    (mYP x).lintegral_prod_right'.aemeasurable).symm
end RankinSelbergTheory.Eu
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.Eu
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
section fd
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul H] {Γ : Subgroup H} [Countable Γ]
theorem fd_ae {μ : Measure H} [SMulInvariantMeasure Γ H μ] {D D' : Set H} (h : IsFundamentalDomain Γ D μ)
    (e : D' =ᵐ[μ] D) (hm : NullMeasurableSet D' μ) : IsFundamentalDomain Γ D' μ where
  nullMeasurableSet := hm
  ae_covers := by
    have : ∀ᵐ x ∂μ, ∀ g : Γ, (g • x ∈ D') = (g • x ∈ D) := ae_all_iff.2 fun g =>
      (measurePreserving_smul g μ).quasiMeasurePreserving.ae_eq e
    filter_upwards [h.ae_covers, this] with x ⟨g, hg⟩ h2
    exact ⟨g, (h2 g).symm ▸ hg⟩
  aedisjoint g g' hgg' := (h.aedisjoint hgg').congr
    (Measure.QuasiMeasurePreserving.smul_ae_eq_of_ae_eq g (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving e)
    (Measure.QuasiMeasurePreserving.smul_ae_eq_of_ae_eq g' (measurePreserving_smul g'⁻¹ μ).quasiMeasurePreserving e)
end fd
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ρ_haar (l : Measure (ArchUnipotent K n)) [l.IsHaarMeasure] (νf : Measure (FiniteAdelicUnipotent K n)) [νf.IsHaarMeasure] :
    ((l.prod νf).map ιU).IsHaarMeasure := by
  have : MeasurableMul (ArchUnipotent K n) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  have : MeasurableMul (FiniteAdelicUnipotent K n) := ⟨fun c => (continuous_const_mul c).measurable, fun c => (continuous_mul_const c).measurable⟩
  have : SFinite l := inferInstance
  have : SFinite νf := inferInstance
  exact ιU.isHaarMeasure_map _
theorem mid : _root_.RankinSelbergTheory.IntegralFactorisation.Mid := by
  intro K _ _ n μ DN ν hμ hD hν
  obtain ⟨hνs, μi, l, hμi, hl, hsecI⟩ := hν
  let μf : Measure (GF K n) := Measure.haar
  have := finiteAdelicGL_haar_isMulRightInvariant μf
  let νf : Measure (FiniteAdelicUnipotent K n) := Measure.haar
  let κ := normalizedHaar (Kf K (Fin n)) univ
  obtain ⟨c0, hc0, e0⟩ := exists_lintegral_haar_eq_mul_lintegral_lintegral μ μi μf
  obtain ⟨c1, c1a, c1b, e1⟩ := lintegral_finiteAdelicGL_iwasawa μf νf κ
  obtain ⟨E, hE, hE0, hE1⟩ := fdρ l νf
  have := ρ_haar l νf
  have := smulInvariantMeasure_UA ((l.prod νf).map ιU)
  have : SMulInvariantMeasure (ΓR K n 0) (G K n) μ := ⟨fun γ s hs => measure_preimage_mul μ (γ : G K n) s⟩
  have hs : Measurable fun z : GF K n × ArchimedeanGL₃ K n => ((z.2, z.1) : G K n) :=
    (continuous_snd.prodMk continuous_fst).measurable
  have hsec := lintegral_eq_lintegral_lintegral_unipotent_mul μ ν μi l hsecI μf νf κ c0 c1 c1b e0 e1
  have hD' : IsFundamentalDomain (ΓR K n 0) (toMeasurable μ DN) μ :=
    fd_ae hD (hD.nullMeasurableSet.toMeasurable_ae_eq) (measurableSet_toMeasurable _ _).nullMeasurableSet
  refine ⟨(l.prod νf).map ιU E * (c0 * c1), mul_ne_zero hE0 (mul_ne_zero (by simpa using hc0) c1a),
    ENNReal.mul_ne_top hE1 (ENNReal.mul_ne_top (by simp) c1b), fun F hF hFN => ?_⟩
  have hFi : ∀ u ∈ AdelicUnipotent₂ K n, ∀ g, F (u * g) = F g := fun u hu g => hFN u (uniT_jG_iff_mem_UA.2 hu) g
  have h := unfold ΓR_le μ ((l.prod νf).map ιU) ((c0 * c1) • ((mfA κ).prod ν)) _ hs hsec
    (measurableSet_toMeasurable _ _) hD' hE hF hFi
  rw [← Measure.restrict_toMeasurable_of_sFinite, h, mul_assoc]
  congr 2
  have hF2 : Measurable fun z : GF K n × ArchimedeanGL₃ K n => F (z.2, z.1) := hF.comp hs
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod _ hF2.aemeasurable,
    lintegral_lintegral_swap (f := fun y x => F (x, y)) hF2.aemeasurable]
  congr 1
  refine lintegral_congr fun x => ?_
  exact lintegral_mfA_eq_tsum κ (hF.comp (continuous_const.prodMk continuous_id).measurable)
end RankinSelbergTheory.Eu
end
end
section
noncomputable section
namespace RankinSelbergTheory.Eu
theorem euler : _root_.RankinSelbergTheory.Euler := _root_.RankinSelbergTheory.IntegralFactorisation.euler mid
end RankinSelbergTheory.Eu
end
end
