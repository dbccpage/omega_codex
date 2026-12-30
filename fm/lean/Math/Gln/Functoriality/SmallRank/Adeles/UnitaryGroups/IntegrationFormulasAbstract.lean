import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductHaarMeasure
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.RepresentationTheory.Admissibility.PolynomialIdentity
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ParabolicIntegrationFormulas
variable {H L : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
structure Dat (U Q K : Subgroup H) (m : L →* H) (d : L → ℝ) (ν : Measure U) : Prop where
  Uc : IsClosed (U : Set H)
  IsClosedParabolicSubgroup : IsClosed (Q : Set H)
  Kc : IsCompact (K : Set H)
  mc : Continuous m
  dc : Continuous d
  dp : ∀ a, 0 < d a
  dm : ∀ a b, d (a * b) = d a * d b
  hom : ∃ Φ : U × L ≃ₜ Q, ∀ p, (Φ p).1 = p.1.1 * m p.2
  iwasawa₃ : ∀ g, ∃ q ∈ Q, ∃ k ∈ K, g = q * k
  mod : ∀ a (f : H → ℝ≥0∞), Measurable f → ∫⁻ u, f (m a * u.1 * (m a)⁻¹) ∂ν = ENNReal.ofReal (d a) * ∫⁻ u, f u.1 ∂ν
variable {U Q K : Subgroup H} {m : L →* H} {d : L → ℝ} {ν : Measure U} [ν.IsHaarMeasure]
  (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (μL : Measure L) [μL.IsHaarMeasure]
  (κ : Measure K) [κ.IsHaarMeasure]
theorem Dat.lc (X : Dat U Q K m d ν) : LocallyCompactSpace U := X.Uc.isClosedEmbedding_subtypeVal.locallyCompactSpace
theorem Dat.m3 (X : Dat U Q K m d ν) : Measurable fun p : K × L × U => p.2.2.1 * m p.2.1 * p.1.1 := by
  have := X.mc
  exact Continuous.measurable (by fun_prop)
theorem Dat.md (X : Dat U Q K m d ν) : Measurable fun a => ENNReal.ofReal (d a) := X.dc.measurable.ennreal_ofReal
theorem Dat.formula (X : Dat U Q K m d ν) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : H → ℝ≥0∞, Measurable φ →
    ∫⁻ g, φ g ∂μ = c * ∫⁻ k, ∫⁻ a, ∫⁻ u, φ (u.1 * m a * k.1) * ENNReal.ofReal (d a) ∂ν ∂μL ∂κ := by
  obtain ⟨Φ, hΦ⟩ := X.hom
  have := X.lc
  have : CompactSpace K := isCompact_iff_compactSpace.1 X.Kc
  have mc := X.mc
  have dc : Continuous fun p : U × L => d p.2 := X.dc.comp continuous_snd
  let α0 := (ν.prod μL).withDensity fun p => ENNReal.ofReal (d p.2)
  have : IsLocallyFiniteMeasure α0 := IsLocallyFiniteMeasure.withDensity_ofReal dc
  have : α0.IsOpenPosMeasure := (withDensity_absolutelyContinuous' dc.measurable.ennreal_ofReal.aemeasurable
    (.of_forall fun p => (ENNReal.ofReal_pos.2 (X.dp _)).ne')).isOpenPosMeasure
  let α := α0.map Φ
  have li : ∀ f : H → ℝ≥0∞, Measurable f → ∫⁻ q, f q.1 ∂α = ∫⁻ a, ∫⁻ u, f (u.1 * m a) * ENNReal.ofReal (d a) ∂ν ∂μL := by
    intro f hf
    have h1 : Measurable fun p : U × L => f (p.1.1 * m p.2) := hf.comp (Continuous.measurable (by fun_prop))
    rw [lintegral_map (f := fun q : Q => f q.1) (hf.comp measurable_subtype_coe) Φ.measurable, lintegral_withDensity_eq_lintegral_mul _
      dc.measurable.ennreal_ofReal (by simpa only [hΦ] using h1), lintegral_prod_symm' _ (by
        simpa only [hΦ] using dc.measurable.ennreal_ofReal.mul h1)]
    simp only [Pi.mul_apply, hΦ, mul_comm]
  have : α.IsMulLeftInvariant := ⟨fun q => by
    refine Measure.ext fun s hs => ?_
    obtain ⟨s, hs', rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    obtain ⟨⟨u0, b⟩, rfl⟩ := Φ.surjective q
    have hi : Measurable (s.indicator (1 : H → ℝ≥0∞)) := measurable_one.indicator hs'
    rw [Measure.map_apply (measurable_const_mul _) hs, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (measurable_const_mul _ hs)]
    calc _ = ∫⁻ q, s.indicator 1 ((Φ (u0, b)).1 * q.1) ∂α := rfl
      _ = ∫⁻ a, ∫⁻ u, s.indicator 1 (u.1 * m (b * a)) * ENNReal.ofReal (d (b * a)) ∂ν ∂μL := by
        rw [li (fun g => s.indicator 1 ((Φ (u0, b)).1 * g)) (hi.comp (measurable_const_mul _))]
        refine lintegral_congr fun a => ?_
        have h2 : Measurable fun g : H => s.indicator (1 : H → ℝ≥0∞) (u0.1 * g * m (b * a)) :=
          hi.comp (Continuous.measurable (by fun_prop))
        have h3 := X.mod b _ h2
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, X.dm,
          ENNReal.ofReal_mul (X.dp b).le, ← mul_assoc, mul_comm _ (ENNReal.ofReal (d b)),
          ← lintegral_mul_left_eq_self (μ := ν) (fun u : U => s.indicator (1 : H → ℝ≥0∞) (u.1 * m (b * a))) u0]
        congr 1
        refine Eq.trans (lintegral_congr fun u => ?_) h3
        rw [hΦ, map_mul]; congr 1; group
      _ = ∫⁻ a, ∫⁻ u, s.indicator 1 (u.1 * m a) * ENNReal.ofReal (d a) ∂ν ∂μL :=
        lintegral_mul_left_eq_self (fun a => ∫⁻ u, s.indicator 1 (u.1 * m a) * ENNReal.ofReal (d a) ∂ν) b
      _ = _ := (li _ hi).symm⟩
  have : IsFiniteMeasureOnCompacts α := Measure.IsFiniteMeasureOnCompacts.map _ Φ
  have : α.IsOpenPosMeasure := Φ.continuous.isOpenPosMeasure_map Φ.surjective
  have hα : α.IsHaarMeasure := {}
  have : κ.IsMulRightInvariant := ⟨fun k => LocalHarmonicAnalysis.HarishChandraAdmissibility.right_K (K := ⊤) κ (by simpa using isCompact_univ) (Subgroup.mem_top k)⟩
  have hβ : κ.inv.IsHaarMeasure := {}
  have hu : {g | ∃ a ∈ Q, ∃ b ∈ K, g = a * b} = univ := eq_univ_of_forall X.iwasawa₃
  obtain ⟨c, c0, c1, h⟩ := WhittakerFunctionals.inProdHaar H Q K μ α κ.inv X.IsClosedParabolicSubgroup X.Kc.isClosed (X.Kc.of_isClosed_subset
    (X.IsClosedParabolicSubgroup.inter X.Kc.isClosed) inter_subset_right) (hu ▸ isOpen_univ) inferInstance inferInstance hα hβ
  refine ⟨c, c0, c1, fun φ hφ => ?_⟩
  have := h φ hφ
  rw [hu, Measure.restrict_univ] at this
  rw [this]; congr 1
  have e : ∀ q : Q, ∫⁻ b, φ (q.1 * (b.1)⁻¹) ∂κ.inv = ∫⁻ k, φ (q.1 * k.1) ∂κ := fun q => by
    rw [Measure.inv_def, lintegral_map (f := fun b : K => φ (q.1 * (b.1)⁻¹))
      (hφ.comp (Continuous.measurable (by fun_prop))) measurable_inv]; simp
  simp only [e]
  have : SFinite α := by have := X.IsClosedParabolicSubgroup.isClosedEmbedding_subtypeVal.locallyCompactSpace; infer_instance
  rw [lintegral_lintegral_swap (f := fun (q : Q) (k : K) => φ (q.1 * k.1))
    (hφ.comp (f := fun p : Q × K => p.1.1 * p.2.1) (Continuous.measurable (by fun_prop))).aemeasurable]
  exact lintegral_congr fun k => li (fun g => φ (g * k.1)) (hφ.comp (measurable_mul_const _))
theorem inv_eq {X I : Type} [mX : MeasurableSpace X] (r : I → X → X) (μ1 μ2 : Measure X)
    (h : ∀ g : X → ℝ≥0∞, Measurable g → (∀ i x, g (r i x) = g x) → ∫⁻ x, g x ∂μ1 = ∫⁻ x, g x ∂μ2)
    {G : X → ℂ} (hG : Measurable G) (hi : ∀ i x, G (r i x) = G x) : ∫ x, G x ∂μ1 = ∫ x, G x ∂μ2 := by
  obtain ⟨m', hm'⟩ : ∃ m' : MeasurableSpace X, ∀ s, MeasurableSet[m'] s ↔ MeasurableSet[mX] s ∧ ∀ i, r i ⁻¹' s = s := ⟨
    { MeasurableSet' := fun s => MeasurableSet s ∧ ∀ i, r i ⁻¹' s = s
      measurableSet_empty := ⟨.empty, fun _ => rfl⟩
      measurableSet_compl := fun s h => ⟨h.1.compl, fun i => by rw [preimage_compl, h.2]⟩
      measurableSet_iUnion := fun f h => ⟨.iUnion fun j => (h j).1, fun i => by
        rw [preimage_iUnion]; exact iUnion_congr fun j => (h j).2 i⟩ }, fun _ => Iff.rfl⟩
  have hm : m' ≤ mX := fun s h => ((hm' s).1 h).1
  have hG' : StronglyMeasurable[m'] G := Measurable.stronglyMeasurable fun s hs =>
    (hm' _).2 ⟨hG hs, fun i => by ext x; simp only [mem_preimage, hi]⟩
  rw [integral_trim hm hG', integral_trim hm hG']
  congr 1
  refine @Measure.ext _ m' _ _ fun s hs => ?_
  rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs]
  replace hs := (hm' s).1 hs
  rw [← lintegral_indicator_one hs.1, ← lintegral_indicator_one hs.1]
  refine h _ (Measurable.indicator (m := mX) (@measurable_const _ _ _ mX _) hs.1) fun i x => ?_
  have : r i x ∈ s ↔ x ∈ s := by rw [← mem_preimage, hs.2]
  classical
  rw [Set.indicator_apply, Set.indicator_apply, if_congr this rfl rfl]; rfl
theorem fd_one {Γ : Subgroup H} [Countable Γ] {D : Set H} (hD : IsFundamentalDomain Γ D μ) :
    ∃ D', MeasurableSet D' ∧ D' =ᵐ[μ] D ∧ ∀ᵐ x ∂μ, ∑' γ : Γ, D'.indicator (1 : H → ℝ≥0∞) (γ.1 * x) = 1 := by
  obtain ⟨D', -, h1, h2⟩ := hD.nullMeasurableSet.exists_measurable_superset_ae_eq
  refine ⟨D', h1, h2, ?_⟩
  have hi : Measurable (D'.indicator (1 : H → ℝ≥0∞)) := measurable_one.indicator h1
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Measurable.ennreal_tsum fun γ => hi.comp (measurable_const_mul _)) measurable_const fun s hs _ => ?_
  rw [lintegral_tsum (f := fun (γ : Γ) x => D'.indicator (1 : H → ℝ≥0∞) (γ.1 * x))
    fun γ => (hi.comp (measurable_const_mul _)).aemeasurable, setLIntegral_one,
    ← lintegral_indicator_one hs, hD.lintegral_eq_tsum']
  refine tsum_congr fun γ => ?_
  rw [← Measure.restrict_congr_set h2, ← lintegral_indicator h1, ← lintegral_indicator hs,
    ← lintegral_mul_left_eq_self (D'.indicator _) γ.1]
  refine lintegral_congr fun x => ?_
  by_cases a : x ∈ s <;> by_cases b : γ.1 * x ∈ D' <;> simp [a, b, Subgroup.smul_def]
end UnitaryWhittaker.ParabolicIntegrationFormulas
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.ParabolicIntegrationFormulas
variable {H L : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [LocallyCompactSpace L] [T2Space L] [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
variable {U Q K : Subgroup H} {m : L →* H} {d : L → ℝ} {ν : Measure U} [ν.IsHaarMeasure]
  {μ : Measure H} [μ.IsHaarMeasure] {μL : Measure L} [μL.IsHaarMeasure] {κ : Measure K} [IsFiniteMeasure κ]
variable (m d ν μL κ) in
def ρ (DL : Set L) (FU : Set U) : Measure H := ((κ.prod ((μL.restrict DL).prod (ν.restrict FU))).withDensity
  fun p => ENNReal.ofReal (d p.2.1)).map fun p => p.2.2.1 * m p.2.1 * p.1.1
variable (X : Dat U Q K m d ν) {DL : Set L} {FU : Set U}
include X
theorem Dat.md3 : Measurable fun p : K × L × U => ENNReal.ofReal (d p.2.1) := X.md.comp measurable_snd.fst
theorem Dat.lint {g : H → ℝ≥0∞} (hg : Measurable g) : ∫⁻ x, g x ∂ρ m d ν μL κ DL FU =
    ∫⁻ k, ∫⁻ a in DL, ∫⁻ u in FU, g (u.1 * m a * k.1) * ENNReal.ofReal (d a) ∂ν ∂μL ∂κ := by
  have := X.lc
  have h := X.md3.mul (hg.comp X.m3)
  rw [ρ, lintegral_map hg X.m3, lintegral_withDensity_eq_lintegral_mul _ X.md3 (g := fun p : K × L × U =>
    g (p.2.2.1 * m p.2.1 * p.1.1)) (hg.comp X.m3)]
  refine (lintegral_prod _ h.aemeasurable).trans (lintegral_congr fun k => ?_)
  refine (lintegral_prod _ (h.comp measurable_prodMk_left).aemeasurable).trans ?_
  simp only [Pi.mul_apply, Function.comp, mul_comm]
theorem Dat.int {G : H → ℂ} (hG : Measurable G) (hi : Integrable G (ρ m d ν μL κ DL FU)) : ∫ x, G x ∂ρ m d ν μL κ DL FU =
    ∫ k, ∫ a in DL, ∫ u in FU, G (u.1 * m a * k.1) * (d a : ℝ) ∂ν ∂μL ∂κ := by
  have := X.lc
  have hn : Measurable fun p : K × L × U => (d p.2.1).toNNReal := (X.dc.measurable.comp measurable_snd.fst).real_toNNReal
  have e : ∀ p : K × L × U, (d p.2.1).toNNReal • G (p.2.2.1 * m p.2.1 * p.1.1) = G (p.2.2.1 * m p.2.1 * p.1.1) * (d p.2.1 : ℝ) :=
    fun p => by rw [NNReal.smul_def, Real.coe_toNNReal _ (X.dp _).le, Complex.real_smul, mul_comm]
  rw [ρ, integrable_map_measure hG.aestronglyMeasurable X.m3.aemeasurable] at hi
  replace hi := (integrable_withDensity_iff_integrable_smul hn).1 hi
  rw [ρ, integral_map X.m3.aemeasurable hG.aestronglyMeasurable]
  refine (integral_withDensity_eq_integral_smul hn _).trans ?_
  simp only [Function.comp, e] at hi ⊢
  rw [integral_prod _ hi]
  exact integral_congr_ae (hi.prod_right_ae.mono fun k hk => integral_prod _ hk)
variable {Λ : Subgroup L} [Countable Λ] {Γ : Subgroup H} [Countable (Γ.subgroupOf U)] (hL : IsFundamentalDomain Λ DL μL)
  (hU : IsFundamentalDomain (Γ.subgroupOf U) FU ν) (h1 : ∀ l ∈ Λ, d l = 1) {c : ℝ≥0∞}
  (hc : ∀ φ : H → ℝ≥0∞, Measurable φ →
    ∫⁻ g, φ g ∂μ = c * ∫⁻ k, ∫⁻ a, ∫⁻ u, φ (u.1 * m a * k.1) * ENNReal.ofReal (d a) ∂ν ∂μL ∂κ)
include hL hU h1 hc
theorem Dat.star {f : H → ℝ≥0∞} (hf : Measurable f) : ∫⁻ g, f g ∂μ =
    c * ∫⁻ x, ∑' p : Λ × Γ.subgroupOf U, f (m p.1.1 * p.2.1.1 * x) ∂ρ m d ν μL κ DL FU := by
  have := X.lc
  have mc := X.mc
  rw [hc f hf, X.lint (g := fun x => ∑' p : Λ × Γ.subgroupOf U, f (m p.1.1 * p.2.1.1 * x))
    (Measurable.ennreal_tsum fun p => hf.comp (measurable_const_mul _))]
  congr 1
  refine lintegral_congr fun k => ?_
  have mm : ∀ y : H, Measurable fun p : L × U => f (y * (p.2.1 * m p.1 * k.1)) * ENNReal.ofReal (d p.1) := fun y =>
    (hf.comp (Continuous.measurable (by fun_prop))).mul (X.md.comp measurable_fst)
  rw [hL.lintegral_eq_tsum'']
  simp only [← ENNReal.tsum_mul_right]
  have e : ∀ a, ∫⁻ u in FU, ∑' p : Λ × Γ.subgroupOf U, f (m p.1.1 * p.2.1.1 * (u.1 * m a * k.1)) * ENNReal.ofReal (d a) ∂ν =
      ∑' l : Λ, ∫⁻ u, f (m l.1 * (u.1 * m a * k.1)) * ENNReal.ofReal (d a) ∂ν := fun a => by
    rw [lintegral_tsum (f := fun (p : Λ × Γ.subgroupOf U) (u : U) => f (m p.1.1 * p.2.1.1 * (u.1 * m a * k.1)) *
      ENNReal.ofReal (d a)) fun p => ((mm _).comp measurable_prodMk_left).aemeasurable, ENNReal.tsum_prod']
    refine tsum_congr fun l => ?_
    rw [hU.lintegral_eq_tsum'']
    refine tsum_congr fun γ => lintegral_congr fun u => ?_
    simp only [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, mul_assoc]
  simp only [e]
  rw [lintegral_tsum (f := fun (l : Λ) a => ∫⁻ u, f (m l.1 * (u.1 * m a * k.1)) * ENNReal.ofReal (d a) ∂ν)
    fun l => (mm _).lintegral_prod_right'.aemeasurable]
  refine tsum_congr fun l => lintegral_congr fun a => ?_
  have := X.mod l.1 (fun g => f (g * m (l.1 * a) * k.1) * ENNReal.ofReal (d a))
    ((hf.comp (Continuous.measurable (by fun_prop))).mul measurable_const)
  rw [h1 _ l.2, ENNReal.ofReal_one, one_mul] at this
  simp only [Subgroup.smul_def, smul_eq_mul, X.dm, h1 _ l.2, one_mul]
  rw [← this]
  refine lintegral_congr fun u => ?_
  rw [map_mul]; congr 2; group
theorem Dat.key (c0 : c ≠ 0) {w g : H → ℝ≥0∞} (hw : Measurable w) (hg : Measurable g)
    (w1 : ∀ᵐ x ∂μ, ∑' p : Λ × Γ.subgroupOf U, w (m p.1.1 * p.2.1.1 * x) = 1)
    (gi : ∀ (p : Λ × Γ.subgroupOf U) x, g (m p.1.1 * p.2.1.1 * x) = g x) :
    ∫⁻ x, w x * g x ∂μ = c * ∫⁻ x, g x ∂ρ m d ν μL κ DL FU := by
  have ac : ρ m d ν μL κ DL FU ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    have := X.star hL hU h1 hc (measurable_one.indicator hs : Measurable (s.indicator (1 : H → ℝ≥0∞)))
    rw [lintegral_indicator_one hs, h0, eq_comm, mul_eq_zero] at this
    rw [← lintegral_indicator_one hs]
    refine le_antisymm ((lintegral_mono fun x => ?_).trans (this.resolve_left c0).le) (zero_le)
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (1, 1))
    simp
  rw [X.star hL hU h1 hc (f := fun x => w x * g x) (hw.mul hg)]
  congr 1
  refine lintegral_congr_ae (Filter.Eventually.mono (ac.ae_le w1) fun x hx => ?_)
  simp only [gi]
  rw [ENNReal.tsum_mul_right, hx, one_mul]
theorem Dat.both (c0 : c ≠ 0) (c1 : c ≠ ⊤) {w : H → ℝ≥0∞} (hw : Measurable w) (μ1 : Measure H)
    (w1 : ∀ᵐ x ∂μ, ∑' p : Λ × Γ.subgroupOf U, w (m p.1.1 * p.2.1.1 * x) = 1)
    (e1 : ∀ g : H → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂μ1 = ∫⁻ x, w x * g x ∂μ) {G : H → ℂ} (hG : Measurable G)
    (gi : ∀ (p : Λ × Γ.subgroupOf U) x, G (m p.1.1 * p.2.1.1 * x) = G x) :
    ∫⁻ x, ‖G x‖ₑ ∂μ1 = ENNReal.ofReal c.toReal *
      ∫⁻ k, ∫⁻ a in DL, ∫⁻ u in FU, ‖G (u.1 * m a * k.1)‖ₑ * ENNReal.ofReal (d a) ∂ν ∂μL ∂κ ∧
    (∫⁻ x, ‖G x‖ₑ ∂μ1 ≠ ⊤ → ∫ x, G x ∂μ1 =
      c.toReal * ∫ k, ∫ a in DL, ∫ u in FU, G (u.1 * m a * k.1) * (d a : ℝ) ∂ν ∂μL ∂κ) := by
  have k : ∀ g : H → ℝ≥0∞, Measurable g → (∀ (p : Λ × Γ.subgroupOf U) x, g (m p.1.1 * p.2.1.1 * x) = g x) →
      ∫⁻ x, g x ∂μ1 = ∫⁻ x, g x ∂(c • ρ m d ν μL κ DL FU) := fun g hg gi => by
    rw [e1 g hg, X.key hL hU h1 hc c0 hw hg w1 gi, lintegral_smul_measure, smul_eq_mul]
  have k1 := k _ hG.enorm fun p x => by rw [gi]
  refine ⟨by rw [k1, lintegral_smul_measure, smul_eq_mul, X.lint hG.enorm, ENNReal.ofReal_toReal c1], fun fin => ?_⟩
  rw [inv_eq (fun (p : Λ × Γ.subgroupOf U) x => m p.1.1 * p.2.1.1 * x) _ _ k hG gi, integral_smul_measure, X.int hG,
    Complex.real_smul]
  exact (integrable_smul_measure c0 c1).1 ⟨hG.aestronglyMeasurable, by rw [HasFiniteIntegral, ← k1]; exact fin.lt_top⟩
end UnitaryWhittaker.ParabolicIntegrationFormulas
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnipotentLayerIntegration
theorem lintegral_unfold_fundamentalDomain {W : Type} [Group W] [MeasurableSpace W] [MeasurableMul W] {Γ : Subgroup W} [Countable Γ] {μ : Measure W}
    [μ.IsMulLeftInvariant] {D : Set W} (hD : IsFundamentalDomain Γ D μ) {f : W → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ x in D, ∑' γ : Γ, f (γ.1 * x) ∂μ := by
  rw [hD.lintegral_eq_tsum'']
  exact (lintegral_tsum fun γ : Γ => (hf.comp (measurable_const_mul γ.1)).aemeasurable).symm
theorem lintegral_unfold_addFundamentalDomain {W : Type} [AddGroup W] [MeasurableSpace W] [MeasurableAdd W] {Γ : AddSubgroup W} [Countable Γ] {μ : Measure W}
    [μ.IsAddLeftInvariant] {D : Set W} (hD : IsAddFundamentalDomain Γ D μ) {f : W → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ x in D, ∑' γ : Γ, f (γ.1 + x) ∂μ := by
  rw [hD.lintegral_eq_tsum'']
  exact (lintegral_tsum fun γ : Γ => (hf.comp (measurable_const_add γ.1)).aemeasurable).symm
theorem iter {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (μ1 : Measure A) (μ2 : Measure B)
    (μ3 : Measure C) [SFinite μ1] [SFinite μ2] [SFinite μ3] {F : A × B × C → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂μ1.prod (μ2.prod μ3) = ∫⁻ v, ∫⁻ t, ∫⁻ x, F (v, t, x) ∂μ3 ∂μ2 ∂μ1 := by
  rw [lintegral_prod _ hF.aemeasurable]
  refine lintegral_congr fun v => ?_
  exact lintegral_prod (fun y => F (v, y)) (hF.comp (by fun_prop)).aemeasurable
variable {N V U T : Type} [Group N] [Group V] [Group U] [AddCommGroup T]
structure UnipotentLayerLaws (m : V →* N) (u : T → N) (e : U →* N) (c : T → T → U) (a : V → T → T) (b : V → U → U) : Prop where
  comm : ∀ x t, e x * u t = u t * e x
  mul : ∀ s t, u s * u t = e (c s t) * u (s + t)
  mu : ∀ v s, m v * u s = u (a v s) * m v
  me : ∀ v x, m v * e x * (m v)⁻¹ = e (b v x)
  surj : ∀ g, ∃ v t x, g = e x * u t * m v
def UnipotentProductMap (m : V →* N) (u : T → N) (e : U →* N) (p : V × T × U) : N := e p.2.2 * u p.2.1 * m p.1
variable {m : V →* N} {u : T → N} {e : U →* N} {c : T → T → U} {a : V → T → T} {b : V → U → U}
theorem UnipotentLayerLaws.r_m (v w t x) : UnipotentProductMap m u e (v, t, x) * m w = UnipotentProductMap m u e (v * w, t, x) := by
  simp [UnipotentProductMap, mul_assoc]
theorem UnipotentLayerLaws.r_u (X : UnipotentLayerLaws m u e c a b) (v t x s) :
    UnipotentProductMap m u e (v, t, x) * u s = UnipotentProductMap m u e (v, t + a v s, x * c t (a v s)) := by
  simp only [UnipotentProductMap, map_mul]
  rw [mul_assoc, X.mu, ← mul_assoc, mul_assoc (e x), X.mul]
  simp only [mul_assoc]
theorem UnipotentLayerLaws.r_e (X : UnipotentLayerLaws m u e c a b) (v t x y) :
    UnipotentProductMap m u e (v, t, x) * e y = UnipotentProductMap m u e (v, t, x * b v y) := by
  simp only [UnipotentProductMap, map_mul]
  have h : m v * e y = e (b v y) * m v := by rw [← X.me]; group
  rw [mul_assoc, h, ← mul_assoc, mul_assoc (e x), ← X.comm, ← mul_assoc]
theorem UnipotentLayerLaws.l_m (X : UnipotentLayerLaws m u e c a b) (δ v t x) :
    UnipotentProductMap m u e (δ * v, t, x) = m δ * UnipotentProductMap m u e (v, a δ⁻¹ t, b δ⁻¹ x) := by
  have h1 : e (b δ⁻¹ x) = (m δ)⁻¹ * e x * m δ := by rw [← X.me]; simp
  have h2 : u (a δ⁻¹ t) = (m δ)⁻¹ * u t * m δ := by
    have := X.mu δ⁻¹ t
    rw [map_inv] at this
    rw [this]; group
  simp only [UnipotentProductMap, map_mul, h1, h2]
  group
theorem UnipotentLayerLaws.l_u (X : UnipotentLayerLaws m u e c a b) (v l t x) :
    UnipotentProductMap m u e (v, l + t, x) = u l * UnipotentProductMap m u e (v, t, x * (c l t)⁻¹) := by
  have h : u (l + t) = (e (c l t))⁻¹ * (u l * u t) := by rw [X.mul]; group
  have h2 : ∀ y, u l * e y = e y * u l := fun y => (X.comm y l).symm
  simp only [UnipotentProductMap, h]
  rw [← mul_assoc (u l), ← mul_assoc (u l), h2]
  simp only [map_mul, map_inv, mul_assoc]
theorem UnipotentLayerLaws.l_e (v t ξ x) : UnipotentProductMap m u e (v, t, ξ * x) = e ξ * UnipotentProductMap m u e (v, t, x) := by
  simp [UnipotentProductMap, mul_assoc]
section meas
variable [MeasurableSpace N] [MeasurableMul N] [MeasurableSpace V] [MeasurableMul V] [MeasurableSpace U]
  [MeasurableMul U] [MeasurableSpace T] [MeasurableAdd T] {mV : Measure V} {mT : Measure T} {mU : Measure U}
  [SFinite mV] [SFinite mT] [SFinite mU]
theorem mJ (hP : Measurable (UnipotentProductMap m u e)) {f : N → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun p : V × T => ∫⁻ x, f (UnipotentProductMap m u e (p.1, p.2, x)) ∂mU :=
  Measurable.lintegral_prod_right' (f := fun q : (V × T) × U => f (UnipotentProductMap m u e (q.1.1, q.1.2, q.2)))
    ((hf.comp hP).comp (by fun_prop))
theorem mI (hP : Measurable (UnipotentProductMap m u e)) {f : N → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun v : V => ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT :=
  Measurable.lintegral_prod_right' (f := fun p : V × T => ∫⁻ x, f (UnipotentProductMap m u e (p.1, p.2, x)) ∂mU) (mJ hP hf)
variable [mV.IsMulRightInvariant] [mT.IsAddRightInvariant] [mU.IsMulRightInvariant]
theorem right_m (hP : Measurable (UnipotentProductMap m u e)) {f : N → ℝ≥0∞} (hf : Measurable f) (w : V) :
    ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x) * m w) ∂mU ∂mT ∂mV = ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT ∂mV := by
  simp only [UnipotentLayerLaws.r_m]
  exact lintegral_mul_right_eq_self (fun v => ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT) w
theorem right_u (X : UnipotentLayerLaws m u e c a b) (hP : Measurable (UnipotentProductMap m u e)) {f : N → ℝ≥0∞} (hf : Measurable f) (s : T) :
    ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x) * u s) ∂mU ∂mT ∂mV = ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT ∂mV := by
  refine lintegral_congr fun v => ?_
  simp only [X.r_u]
  have h1 : ∀ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t + a v s, x * c t (a v s))) ∂mU = ∫⁻ x, f (UnipotentProductMap m u e (v, t + a v s, x)) ∂mU :=
    fun t => lintegral_mul_right_eq_self (fun x => f (UnipotentProductMap m u e (v, t + a v s, x))) (c t (a v s))
  simp only [h1]
  exact lintegral_add_right_eq_self (fun t => ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU) (a v s)
theorem right_e (X : UnipotentLayerLaws m u e c a b) (hP : Measurable (UnipotentProductMap m u e)) {f : N → ℝ≥0∞} (hf : Measurable f) (y : U) :
    ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x) * e y) ∂mU ∂mT ∂mV = ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT ∂mV := by
  refine lintegral_congr fun v => lintegral_congr fun t => ?_
  simp only [X.r_e]
  exact lintegral_mul_right_eq_self (fun x => f (UnipotentProductMap m u e (v, t, x))) (b v y)
theorem right_inv (X : UnipotentLayerLaws m u e c a b) (hP : Measurable (UnipotentProductMap m u e)) {f : N → ℝ≥0∞} (hf : Measurable f) (g : N) :
    ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x) * g) ∂mU ∂mT ∂mV = ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT ∂mV := by
  obtain ⟨w, s, y, rfl⟩ := X.surj g
  have e1 : ∀ p, p * (e y * u s * m w) = p * e y * u s * m w := fun p => by simp only [mul_assoc]
  simp only [e1]
  have hf1 := hf.comp (measurable_mul_const (m w))
  have hf2 := hf1.comp (measurable_mul_const (u s))
  exact (right_e X hP hf2 y).trans ((right_u X hP hf1 s).trans (right_m hP hf w))
end meas
end UnitaryWhittaker.UnipotentLayerIntegration
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnipotentLayerIntegration
variable {N V U T : Type} [Group N] [Group V] [Group U] [AddCommGroup T]
  {m : V →* N} {u : T → N} {e : U →* N} {c : T → T → U} {a : V → T → T} {b : V → U → U}
  [MeasurableSpace N] [MeasurableMul N] [MeasurableSpace V] [MeasurableMul V] [MeasurableSpace U]
  [MeasurableMul U] [MeasurableSpace T] [MeasurableAdd T] {mV : Measure V} {mT : Measure T} {mU : Measure U}
  [SFinite mV] [SFinite mT] [SFinite mU] [mV.IsMulLeftInvariant] [mT.IsAddLeftInvariant] [mU.IsMulLeftInvariant]
  [mU.IsMulRightInvariant]
  {Γv : Subgroup V} {Λ : AddSubgroup T} {Γu : Subgroup U} [Countable Γv] [Countable Λ] [Countable Γu]
  {EV : Set V} {FX : Set T} {FU : Set U}
def TripleLatticeSum (m : V →* N) (u : T → N) (e : U →* N) (Γv : Subgroup V) (Λ : AddSubgroup T) (Γu : Subgroup U) (f : N → ℝ≥0∞) (y : N) : ℝ≥0∞ :=
  ∑' δ : Γv, ∑' l : Λ, ∑' ξ : Γu, f (m δ.1 * (u l.1 * (e ξ.1 * y)))
theorem step3 (hFU : IsFundamentalDomain Γu FU mU) (hP : Measurable (UnipotentProductMap m u e)) {f : N → ℝ≥0∞} (hf : Measurable f) (v t) :
    ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU = ∫⁻ x in FU, ∑' ξ : Γu, f (e ξ.1 * UnipotentProductMap m u e (v, t, x)) ∂mU := by
  rw [lintegral_unfold_fundamentalDomain hFU (f := fun x => f (UnipotentProductMap m u e (v, t, x))) ((hf.comp hP).comp (by fun_prop))]
  simp only [UnipotentLayerLaws.l_e]
theorem step2 (X : UnipotentLayerLaws m u e c a b) (hFX : IsAddFundamentalDomain Λ FX mT) (hP : Measurable (UnipotentProductMap m u e))
    {f : N → ℝ≥0∞} (hf : Measurable f) (v) :
    ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT = ∫⁻ t in FX, ∑' l : Λ, ∫⁻ x, f (u l.1 * UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT := by
  rw [lintegral_unfold_addFundamentalDomain hFX (f := fun t => ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU) ((mJ hP hf).comp measurable_prodMk_left)]
  refine lintegral_congr fun t => tsum_congr fun l => ?_
  simp only [X.l_u]
  exact lintegral_mul_right_eq_self (fun x => f (u l.1 * UnipotentProductMap m u e (v, t, x))) _
theorem step1 (X : UnipotentLayerLaws m u e c a b) (hEV : IsFundamentalDomain Γv EV mV) (hP : Measurable (UnipotentProductMap m u e))
    (ha : ∀ δ ∈ Γv, ∀ G : T → ℝ≥0∞, Measurable G → ∫⁻ t, G (a δ t) ∂mT = ∫⁻ t, G t ∂mT)
    (hb : ∀ δ ∈ Γv, ∀ G : U → ℝ≥0∞, Measurable G → ∫⁻ t, G (b δ t) ∂mU = ∫⁻ t, G t ∂mU)
    {f : N → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT ∂mV =
      ∫⁻ v in EV, ∑' δ : Γv, ∫⁻ t, ∫⁻ x, f (m δ.1 * UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT ∂mV := by
  rw [lintegral_unfold_fundamentalDomain hEV (mI hP hf)]
  refine lintegral_congr fun v => tsum_congr fun δ => ?_
  simp only [X.l_m]
  have hf' := hf.comp (measurable_const_mul (m δ.1))
  have h1 : ∀ t, ∫⁻ x, f (m δ.1 * UnipotentProductMap m u e (v, a δ.1⁻¹ t, b δ.1⁻¹ x)) ∂mU = ∫⁻ x, f (m δ.1 * UnipotentProductMap m u e (v, a δ.1⁻¹ t, x)) ∂mU :=
    fun t => hb _ (inv_mem δ.2) (fun x => f (m δ.1 * UnipotentProductMap m u e (v, a δ.1⁻¹ t, x))) ((hf'.comp hP).comp (by fun_prop))
  simp only [h1]
  exact ha _ (inv_mem δ.2) (fun t => ∫⁻ x, f (m δ.1 * UnipotentProductMap m u e (v, t, x)) ∂mU) ((mJ hP hf').comp measurable_prodMk_left)
theorem unfold (X : UnipotentLayerLaws m u e c a b) (hEV : IsFundamentalDomain Γv EV mV) (hFX : IsAddFundamentalDomain Λ FX mT)
    (hFU : IsFundamentalDomain Γu FU mU) (hP : Measurable (UnipotentProductMap m u e))
    (ha : ∀ δ ∈ Γv, ∀ G : T → ℝ≥0∞, Measurable G → ∫⁻ t, G (a δ t) ∂mT = ∫⁻ t, G t ∂mT)
    (hb : ∀ δ ∈ Γv, ∀ G : U → ℝ≥0∞, Measurable G → ∫⁻ t, G (b δ t) ∂mU = ∫⁻ t, G t ∂mU)
    {f : N → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT ∂mV =
      ∫⁻ v in EV, ∫⁻ t in FX, ∫⁻ x in FU, TripleLatticeSum m u e Γv Λ Γu f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT ∂mV := by
  rw [step1 X hEV hP ha hb hf]
  refine lintegral_congr fun v => ?_
  have mf : ∀ (δ : Γv) (l : Λ) (ξ : Γu), Measurable fun y => f (m δ.1 * (u l.1 * (e ξ.1 * y))) := fun δ l ξ =>
    hf.comp ((measurable_const_mul _).comp ((measurable_const_mul _).comp (measurable_const_mul _)))
  have mp : ∀ t, Measurable fun x => UnipotentProductMap m u e (v, t, x) := fun t => hP.comp (by fun_prop)
  have mq : Measurable fun q : T × U => UnipotentProductMap m u e (v, q.1, q.2) := hP.comp (by fun_prop)
  have m3 : ∀ (δ : Γv) (l : Λ), Measurable fun q : T × U => ∑' ξ : Γu, f (m δ.1 * (u l.1 * (e ξ.1 * UnipotentProductMap m u e (v, q.1, q.2)))) :=
    fun δ l => Measurable.ennreal_tsum fun ξ => (mf δ l ξ).comp mq
  have m2 : ∀ δ : Γv, Measurable fun q : T × U => ∑' l : Λ, ∑' ξ : Γu, f (m δ.1 * (u l.1 * (e ξ.1 * UnipotentProductMap m u e (v, q.1, q.2)))) :=
    fun δ => Measurable.ennreal_tsum fun l => m3 δ l
  have e3 : ∀ (δ : Γv) t, ∫⁻ x in FU, ∑' l : Λ, ∑' ξ : Γu, f (m δ.1 * (u l.1 * (e ξ.1 * UnipotentProductMap m u e (v, t, x)))) ∂mU =
      ∑' l : Λ, ∫⁻ x in FU, ∑' ξ : Γu, f (m δ.1 * (u l.1 * (e ξ.1 * UnipotentProductMap m u e (v, t, x)))) ∂mU := fun δ t =>
    lintegral_tsum fun l => ((m3 δ l).comp (f := fun x => (t, x)) (by fun_prop)).aemeasurable
  have e2 : ∀ t, ∫⁻ x in FU, ∑' δ : Γv, ∑' l : Λ, ∑' ξ : Γu, f (m δ.1 * (u l.1 * (e ξ.1 * UnipotentProductMap m u e (v, t, x)))) ∂mU =
      ∑' δ : Γv, ∫⁻ x in FU, ∑' l : Λ, ∑' ξ : Γu, f (m δ.1 * (u l.1 * (e ξ.1 * UnipotentProductMap m u e (v, t, x)))) ∂mU := fun t =>
    lintegral_tsum fun δ => ((m2 δ).comp (f := fun x => (t, x)) (by fun_prop)).aemeasurable
  have mi : ∀ δ : Γv, Measurable fun t => ∫⁻ x in FU, ∑' l : Λ, ∑' ξ : Γu, f (m δ.1 * (u l.1 * (e ξ.1 * UnipotentProductMap m u e (v, t, x)))) ∂mU :=
    fun δ => Measurable.lintegral_prod_right' (f := fun q : T × U => _) (m2 δ)
  simp only [TripleLatticeSum, e2]
  rw [lintegral_tsum fun δ => (mi δ).aemeasurable]
  refine tsum_congr fun δ => ?_
  have hf1 := hf.comp (measurable_const_mul (m δ.1))
  refine (step2 (f := fun y => f (m δ.1 * y)) X hFX hP hf1 v).trans (lintegral_congr fun t => ?_)
  rw [e3]
  refine tsum_congr fun l => ?_
  exact step3 (f := fun y => f (m δ.1 * (u l.1 * y))) hFU hP (hf1.comp (measurable_const_mul (u l.1))) v t
end UnitaryWhittaker.UnipotentLayerIntegration
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnipotentLayerIntegration
variable {N V U T : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N] [T2Space N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
theorem bdd {Γ : Subgroup N} [Countable Γ] {ν : Measure N} [ν.IsHaarMeasure] {F K : Set N}
    (hF : IsFundamentalDomain Γ F ν) (hK : IsCompact K) (hFK : F ⊆ K) {G : N → ℂ} (hG : Continuous G)
    (hi : ∀ γ ∈ Γ, ∀ x, G (γ * x) = G x) : ∃ M, ∀ x, ‖G x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨M, fun x => ?_⟩
  by_contra c
  push Not at c
  have ho : IsOpen {x | M < ‖G x‖} := isOpen_lt continuous_const hG.norm
  have h0 : ν {x | M < ‖G x‖} = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hF.ae_covers)
    intro y hy hc
    obtain ⟨γ, hγ⟩ := hc
    have : ‖G (γ.1 * y)‖ ≤ M := hM _ (hFK hγ)
    rw [hi _ γ.2] at this
    exact absurd hy (not_lt.2 this)
  exact (ho.measure_pos ν ⟨x, c⟩).ne' h0
variable [Group V] [Group U] [AddCommGroup T]
  {m : V →* N} {u : T → N} {e : U →* N} {c : T → T → U} {a : V → T → T} {b : V → U → U}
  [MeasurableSpace V] [MeasurableMul V] [MeasurableSpace U]
  [MeasurableMul U] [MeasurableSpace T] [MeasurableAdd T] [TopologicalSpace V] [TopologicalSpace T] [TopologicalSpace U]
  {mV : Measure V} {mT : Measure T} {mU : Measure U}
  [SFinite mV] [SFinite mT] [SFinite mU] [mV.IsMulLeftInvariant] [mT.IsAddLeftInvariant] [mU.IsMulLeftInvariant]
  [mV.IsMulRightInvariant] [mT.IsAddRightInvariant] [mU.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts mV] [IsFiniteMeasureOnCompacts mT] [IsFiniteMeasureOnCompacts mU]
theorem scal (X : UnipotentLayerLaws m u e c a b) (hP : Measurable (UnipotentProductMap m u e))
    (prop : ∀ K : Set N, IsCompact K → ∃ (Cv : Set V) (Ct : Set T) (Cu : Set U), IsCompact Cv ∧ IsCompact Ct ∧ IsCompact Cu ∧
      ∀ v t x, UnipotentProductMap m u e (v, t, x) ∈ K → v ∈ Cv ∧ t ∈ Ct ∧ x ∈ Cu)
    (ν : Measure N) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] :
    ∃ k : ℝ≥0, (mV.prod (mT.prod mU)).map (UnipotentProductMap m u e) = k • ν := by
  set P := mV.prod (mT.prod mU)
  set ν' := P.map (UnipotentProductMap m u e) with hν'
  have hm : ∀ f : N → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂ν' = ∫⁻ v, ∫⁻ t, ∫⁻ x, f (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT ∂mV :=
    fun f hf => by rw [hν', lintegral_map hf hP]; exact iter _ _ _ (hf.comp hP)
  have ri : ν'.IsMulRightInvariant := ⟨fun g => Measure.ext_of_lintegral _ fun f hf => by
    rw [lintegral_map hf (measurable_mul_const g)]
    exact (hm (fun y => f (y * g)) (hf.comp (measurable_mul_const g))).trans ((right_inv X hP hf g).trans (hm f hf).symm)⟩
  have fc : IsFiniteMeasureOnCompacts ν' := ⟨fun K hK => by
    rw [hν', Measure.map_apply hP hK.measurableSet]
    obtain ⟨Cv, Ct, Cu, h1, h2, h3, h⟩ := prop K hK
    refine lt_of_le_of_lt (measure_mono (t := Cv ×ˢ (Ct ×ˢ Cu)) ?_) ?_
    · rintro ⟨v, t, x⟩ hp
      obtain ⟨a1, a2, a3⟩ := h v t x hp
      exact ⟨a1, a2, a3⟩
    · rw [Measure.prod_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top h1.measure_lt_top (ENNReal.mul_lt_top h2.measure_lt_top h3.measure_lt_top)⟩
  haveI : ν.inv.IsHaarMeasure := { toIsFiniteMeasureOnCompacts := inferInstance, toIsMulLeftInvariant := inferInstance,
                                    toIsOpenPosMeasure := inferInstance }
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, ν'.inv = k • ν.inv := ⟨_, Measure.isMulLeftInvariant_eq_smul _ _⟩
  have e2 := congrArg Measure.inv hk
  rw [Measure.inv_inv, Measure.inv_def (k • ν.inv), Measure.map_smul, ← Measure.inv_def, Measure.inv_inv] at e2
  exact ⟨k, e2⟩
  all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
theorem smoothedVectors_eq_tsum {Γv : Subgroup V} {Λ : AddSubgroup T} {Γu : Subgroup U} [Countable Γv] [Countable Λ] [Countable Γu]
    {Γ : Subgroup N} (hm : ∀ q : Γv × Λ × Γu, m q.1.1 * (u q.2.1.1 * e q.2.2.1) ∈ Γ)
    (bij : Function.Bijective fun q : Γv × Λ × Γu => (⟨m q.1.1 * (u q.2.1.1 * e q.2.2.1), hm q⟩ : Γ)) (f : N → ℝ≥0∞) (y : N) :
    TripleLatticeSum m u e Γv Λ Γu f y = ∑' γ : Γ, f (γ.1 * y) := by
  rw [← (Equiv.ofBijective _ bij).tsum_eq (fun γ : Γ => f (γ.1 * y)), ENNReal.tsum_prod']
  refine tsum_congr fun δ => ?_
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun l => tsum_congr fun ξ => ?_
  simp [mul_assoc]
variable {Γv : Subgroup V} {Λ : AddSubgroup T} {Γu : Subgroup U} [Countable Γv] [Countable Λ] [Countable Γu]
  {EV : Set V} {FX : Set T} {FU : Set U} {Γ : Subgroup N} [Countable Γ] {F : Set N}
theorem integration_formula_nonneg (X : UnipotentLayerLaws m u e c a b) (hP : Measurable (UnipotentProductMap m u e))
    (prop : ∀ K : Set N, IsCompact K → ∃ (Cv : Set V) (Ct : Set T) (Cu : Set U), IsCompact Cv ∧ IsCompact Ct ∧ IsCompact Cu ∧
      ∀ v t x, UnipotentProductMap m u e (v, t, x) ∈ K → v ∈ Cv ∧ t ∈ Ct ∧ x ∈ Cu)
    (hEV : IsFundamentalDomain Γv EV mV) (hFX : IsAddFundamentalDomain Λ FX mT) (hFU : IsFundamentalDomain Γu FU mU)
    (ha : ∀ δ ∈ Γv, ∀ G : T → ℝ≥0∞, Measurable G → ∫⁻ t, G (a δ t) ∂mT = ∫⁻ t, G t ∂mT)
    (hb : ∀ δ ∈ Γv, ∀ G : U → ℝ≥0∞, Measurable G → ∫⁻ t, G (b δ t) ∂mU = ∫⁻ t, G t ∂mU)
    (hm : ∀ q : Γv × Λ × Γu, m q.1.1 * (u q.2.1.1 * e q.2.2.1) ∈ Γ)
    (bij : Function.Bijective fun q : Γv × Λ × Γu => (⟨m q.1.1 * (u q.2.1.1 * e q.2.2.1), hm q⟩ : Γ))
    (ν : Measure N) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (hF : IsFundamentalDomain Γ F ν) (h1 : ν F = 1)
    (hV1 : mV EV = 1) (hT1 : mT FX = 1) (hU1 : mU FU = 1) {g : N → ℝ≥0∞} (hg : Measurable g)
    (hi : ∀ γ : Γ, ∀ x, g (γ.1 * x) = g x) :
    ∫⁻ x in F, g x ∂ν = ∫⁻ p, g (UnipotentProductMap m u e p) ∂(mV.restrict EV).prod ((mT.restrict FX).prod (mU.restrict FU)) := by
  obtain ⟨k, hk⟩ := scal (mV := mV) (mT := mT) (mU := mU) X hP prop ν
  obtain ⟨D, d1, d2, d3⟩ := UnitaryWhittaker.ParabolicIntegrationFormulas.fd_one ν hF
  have hPr : (mV.restrict EV).prod ((mT.restrict FX).prod (mU.restrict FU)) ≪ mV.prod (mT.prod mU) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact Measure.restrict_le_self.absolutelyContinuous
  have d4 : ∀ᵐ p ∂(mV.restrict EV).prod ((mT.restrict FX).prod (mU.restrict FU)),
      ∑' γ : Γ, D.indicator (1 : N → ℝ≥0∞) (γ.1 * UnipotentProductMap m u e p) = 1 := by
    refine hPr.ae_le (ae_of_ae_map (p := fun y => ∑' γ : Γ, D.indicator (1 : N → ℝ≥0∞) (γ.1 * y) = 1) hP.aemeasurable ?_)
    rw [hk]
    exact Measure.ae_smul_measure d3 k
  have key : ∀ g : N → ℝ≥0∞, Measurable g → (∀ γ : Γ, ∀ x, g (γ.1 * x) = g x) → k * ∫⁻ x in F, g x ∂ν =
      ∫⁻ p, g (UnipotentProductMap m u e p) ∂(mV.restrict EV).prod ((mT.restrict FX).prod (mU.restrict FU)) := fun g hg hi => by
    have hf : Measurable (D.indicator g) := hg.indicator d1
    have e1 : ∫⁻ x, D.indicator g x ∂(mV.prod (mT.prod mU)).map (UnipotentProductMap m u e) = k * ∫⁻ x in F, g x ∂ν := by
      rw [hk, lintegral_smul_measure, lintegral_indicator d1, Measure.restrict_congr_set d2]; rfl
    rw [← e1, lintegral_map hf hP]
    refine (iter _ _ _ (F := fun p => D.indicator g (UnipotentProductMap m u e p)) (hf.comp hP)).trans ?_
    rw [unfold X hEV hFX hFU hP ha hb hf]
    have hS : Measurable fun y => TripleLatticeSum m u e Γv Λ Γu (D.indicator g) y :=
      Measurable.ennreal_tsum fun δ => Measurable.ennreal_tsum fun l => Measurable.ennreal_tsum fun ξ =>
        hf.comp ((measurable_const_mul _).comp ((measurable_const_mul _).comp (measurable_const_mul _)))
    refine (iter _ _ _ (F := fun p => TripleLatticeSum m u e Γv Λ Γu (D.indicator g) (UnipotentProductMap m u e p)) (hS.comp hP)).symm.trans ?_
    refine lintegral_congr_ae (d4.mono fun p hp => ?_)
    beta_reduce
    rw [smoothedVectors_eq_tsum hm bij]
    have : ∀ γ : Γ, D.indicator g (γ.1 * UnipotentProductMap m u e p) = g (UnipotentProductMap m u e p) * D.indicator (1 : N → ℝ≥0∞) (γ.1 * UnipotentProductMap m u e p) := fun γ => by
      by_cases h : γ.1 * UnipotentProductMap m u e p ∈ D <;> simp [h, hi]
    simp only [this]
    rw [ENNReal.tsum_mul_left, hp, mul_one]
  have hk1 : (k : ℝ≥0∞) = 1 := by
    haveI : IsProbabilityMeasure (mV.restrict EV) := ⟨by simp [hV1]⟩
    haveI : IsProbabilityMeasure (mT.restrict FX) := ⟨by simp [hT1]⟩
    haveI : IsProbabilityMeasure (mU.restrict FU) := ⟨by simp [hU1]⟩
    have := key (fun _ => 1) measurable_const fun _ _ => rfl
    rwa [setLIntegral_one, h1, mul_one, lintegral_const, measure_univ, one_mul] at this
  have := key g hg hi
  rwa [hk1, one_mul] at this
theorem main (X : UnipotentLayerLaws m u e c a b) (hP : Measurable (UnipotentProductMap m u e))
    (prop : ∀ K : Set N, IsCompact K → ∃ (Cv : Set V) (Ct : Set T) (Cu : Set U), IsCompact Cv ∧ IsCompact Ct ∧ IsCompact Cu ∧
      ∀ v t x, UnipotentProductMap m u e (v, t, x) ∈ K → v ∈ Cv ∧ t ∈ Ct ∧ x ∈ Cu)
    (hEV : IsFundamentalDomain Γv EV mV) (hFX : IsAddFundamentalDomain Λ FX mT) (hFU : IsFundamentalDomain Γu FU mU)
    (ha : ∀ δ ∈ Γv, ∀ G : T → ℝ≥0∞, Measurable G → ∫⁻ t, G (a δ t) ∂mT = ∫⁻ t, G t ∂mT)
    (hb : ∀ δ ∈ Γv, ∀ G : U → ℝ≥0∞, Measurable G → ∫⁻ t, G (b δ t) ∂mU = ∫⁻ t, G t ∂mU)
    (hm : ∀ q : Γv × Λ × Γu, m q.1.1 * (u q.2.1.1 * e q.2.2.1) ∈ Γ)
    (bij : Function.Bijective fun q : Γv × Λ × Γu => (⟨m q.1.1 * (u q.2.1.1 * e q.2.2.1), hm q⟩ : Γ))
    (ν : Measure N) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (hF : IsFundamentalDomain Γ F ν) (h1 : ν F = 1)
    (hV1 : mV EV = 1) (hT1 : mT FX = 1) (hU1 : mU FU = 1) {K : Set N} (hK : IsCompact K) (hFK : F ⊆ K)
    {G : N → ℂ} (hG : Continuous G) (hi : ∀ γ ∈ Γ, ∀ x, G (γ * x) = G x) :
    ∫ x in F, G x ∂ν = ∫ v in EV, ∫ t in FX, ∫ x in FU, G (UnipotentProductMap m u e (v, t, x)) ∂mU ∂mT ∂mV := by
  haveI : IsProbabilityMeasure (mV.restrict EV) := ⟨by simp [hV1]⟩
  haveI : IsProbabilityMeasure (mT.restrict FX) := ⟨by simp [hT1]⟩
  haveI : IsProbabilityMeasure (mU.restrict FU) := ⟨by simp [hU1]⟩
  obtain ⟨M, hM⟩ := bdd hF hK hFK hG hi
  have mG := hG.measurable
  have h2 : ∫ x in F, G x ∂ν = ∫ x, G x ∂((mV.restrict EV).prod ((mT.restrict FX).prod (mU.restrict FU))).map (UnipotentProductMap m u e) :=
    UnitaryWhittaker.ParabolicIntegrationFormulas.inv_eq (fun (γ : Γ) x => γ.1 * x) _ _ (fun g hg hi' => by
      rw [lintegral_map hg hP]
      exact integration_formula_nonneg X hP prop hEV hFX hFU ha hb hm bij ν hF h1 hV1 hT1 hU1 hg hi') mG fun γ x => hi _ γ.2 x
  have mc : Measurable fun p => G (UnipotentProductMap m u e p) := mG.comp hP
  have ib : ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] {f : Y → N}, Measurable f →
      Integrable (fun y => G (f y)) μ := fun μ _ f hf =>
    Integrable.of_bound (mG.comp hf).aestronglyMeasurable M (.of_forall fun y => hM _)
  rw [h2, integral_map hP.aemeasurable mG.aestronglyMeasurable, integral_prod _ (ib _ hP)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  exact integral_prod _ (ib _ (hP.comp (by fun_prop)))
end UnitaryWhittaker.UnipotentLayerIntegration
end
end
