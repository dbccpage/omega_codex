import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.UnimodularQuotient
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.Density
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.FourierInjectivity
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison
section A
variable {L V : Type} [MeasurableSpace L] [MeasurableSpace V]
theorem sigmaFinite_of_lintegral_eq_iterated (μ₀ ν₀ : Measure L) [SigmaFinite μ₀] (v : Measure V) [SFinite v] (hv : v ≠ 0) {T : L × V → L} (mT : Measurable T)
    {c : ℝ≥0∞} (c0 : c ≠ 0)
    (h : ∀ f : L → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ₀ = c * ∫⁻ x, ∫⁻ Y, f (T (x, Y)) ∂v ∂ν₀) : SigmaFinite ν₀ := by
  obtain ⟨g, g0, mg, gI⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ₀ (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
  have mg' : Measurable fun x => (g x : ℝ≥0∞) := mg.coe_nnreal_ennreal
  set b : L → ℝ≥0∞ := fun x => ∫⁻ Y, g (T (x, Y)) ∂v with hb
  have mb : Measurable b := Measurable.lintegral_prod_right' (f := fun p : L × V => (g (T p) : ℝ≥0∞)) (mg'.comp mT)
  have bpos : ∀ x, 0 < b x := fun x => by
    have mY : Measurable fun Y => (g (T (x, Y)) : ℝ≥0∞) := mg'.comp (mT.comp measurable_prodMk_left)
    rw [hb, lintegral_pos_iff_support mY]
    have : Function.support (fun Y => (g (T (x, Y)) : ℝ≥0∞)) = univ := by
      ext Y; simp [(g0 _).ne']
    rw [this]
    exact Measure.measure_univ_pos.2 hv
  have exists_finite_extension_eigenvalues_mem : ∫⁻ x, b x ∂ν₀ ≠ ∞ := fun e => by
    have k := h _ mg'
    rw [e, ENNReal.mul_top c0] at k
    rw [k] at gI
    exact absurd gI (by simp)
  let S : ℕ → Set L := fun k => {x | ((k : ℝ≥0∞) + 1)⁻¹ ≤ b x}
  have mS : ∀ k, MeasurableSet (S k) := fun k => measurableSet_le measurable_const mb
  have fS : ∀ k, ν₀ (S k) < ∞ := fun k => by
    have e := meas_ge_le_lintegral_div (μ := ν₀) mb.aemeasurable (ε := ((k : ℝ≥0∞) + 1)⁻¹) (by simp) (by simp)
    refine e.trans_lt (ENNReal.div_lt_top exists_finite_extension_eigenvalues_mem (by simp))
  have cov : ⋃ k, S k = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (bpos x).ne'
    refine ⟨k, ?_⟩
    have : ((k : ℝ≥0∞) + 1)⁻¹ ≤ (k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
    exact this.trans hk.le
  exact ⟨⟨{ set := S, set_mem := fun _ => trivial, finite := fS, spanning := cov }⟩⟩
theorem mu_eq (μ₀ ν₀ : Measure L) (v : Measure V) [SFinite v] {T : L × V → L} (mT : Measurable T) [SFinite ν₀]
    {c : ℝ≥0∞} (c0 : c ≠ 0) (c1 : c ≠ ∞)
    (h : ∀ f : L → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ₀ = c * ∫⁻ x, ∫⁻ Y, f (T (x, Y)) ∂v ∂ν₀) :
    c⁻¹ • μ₀ = (ν₀.prod v).map T := by
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  rw [lintegral_smul_measure, lintegral_map mf mT, lintegral_prod (fun z => f (T z)) (mf.comp mT).aemeasurable, h f mf, smul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel c0 c1, one_mul]
theorem pi_split {ι : Type} [Fintype ι] (a : Measure L) (b : Measure V) [SigmaFinite a] [SigmaFinite b] {W : Type}
    [MeasurableSpace W] {φ : L × V → W} (mφ : Measurable φ) [SigmaFinite ((a.prod b).map φ)] :
    Measure.pi (fun _ : ι => (a.prod b).map φ) =
      ((Measure.pi fun _ : ι => a).prod (Measure.pi fun _ : ι => b)).map (fun p i => φ (p.1 i, p.2 i)) := by
  have e := measurePreserving_arrowProdEquivProdArrow L V ι (fun _ => a) (fun _ => b)
  rw [← Measure.pi_map_pi (f := fun _ : ι => φ) (μ := fun _ : ι => a.prod b) (fun _ => mφ.aemeasurable), ← e.map_eq,
    Measure.map_map (by fun_prop) e.measurable]
  rfl
end A
theorem prod_split {A₁ A₂ X₁ X₂ Y₁ Y₂ : Type} [MeasurableSpace A₁] [MeasurableSpace A₂] [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂] (x₁ : Measure X₁) (x₂ : Measure X₂) (y₁ : Measure Y₁) (y₂ : Measure Y₂)
    [SFinite x₁] [SFinite x₂] [SFinite y₁] [SFinite y₂] {φ₁ : X₁ × Y₁ → A₁} {φ₂ : X₂ × Y₂ → A₂} (m₁ : Measurable φ₁) (m₂ : Measurable φ₂)
    [SFinite ((x₂.prod y₂).map φ₂)] (f : A₁ × A₂ → ℝ≥0∞) (mf : Measurable f) :
    ∫⁻ z, f z ∂(((x₁.prod y₁).map φ₁).prod ((x₂.prod y₂).map φ₂)) =
      ∫⁻ x, ∫⁻ y, f (φ₁ (x.1, y.1), φ₂ (x.2, y.2)) ∂(y₁.prod y₂) ∂(x₁.prod x₂) := by
  have G : Measurable fun q : (X₁ × Y₁) × (X₂ × Y₂) => f (φ₁ q.1, φ₂ q.2) := mf.comp ((m₁.comp measurable_fst).prodMk (m₂.comp measurable_snd))
  have G' : Measurable fun q : (X₁ × X₂) × (Y₁ × Y₂) => f (φ₁ (q.1.1, q.2.1), φ₂ (q.1.2, q.2.2)) := mf.comp
    ((m₁.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      (m₂.comp ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
  rw [lintegral_prod _ mf.aemeasurable, lintegral_map (by
      exact Measurable.lintegral_prod_right' (f := f)  mf) m₁, lintegral_prod _ (by
      exact (Measurable.lintegral_prod_right' (f := f) mf).comp m₁ |>.aemeasurable)]
  have s1 : ∀ p, ∫⁻ b, f (φ₁ p, b) ∂((x₂.prod y₂).map φ₂) = ∫⁻ x₂', ∫⁻ y₂', f (φ₁ p, φ₂ (x₂', y₂')) ∂y₂ ∂x₂ := fun p => by
    have mp : Measurable fun b => f (φ₁ p, b) := mf.comp measurable_prodMk_left
    rw [lintegral_map mp m₂, lintegral_prod (fun z => f (φ₁ p, φ₂ z)) (mp.comp m₂).aemeasurable]
  simp_rw [s1]
  rw [lintegral_prod _ G'.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun a => ?_
  have s2 : ∀ b, ∫⁻ y, f (φ₁ ((a, b).1, y.1), φ₂ ((a, b).2, y.2)) ∂(y₁.prod y₂) =
      ∫⁻ c, ∫⁻ d, f (φ₁ (a, c), φ₂ (b, d)) ∂y₂ ∂y₁ := fun b => by
    rw [lintegral_prod]
    exact (G'.comp (measurable_prodMk_left (x := (a, b)))).aemeasurable
  simp_rw [s2]
  refine lintegral_lintegral_swap ?_
  have : Measurable fun q : Y₁ × X₂ => ∫⁻ d, f (φ₁ (a, q.1), φ₂ (q.2, d)) ∂y₂ :=
    Measurable.lintegral_prod_right' (f := fun r : (Y₁ × X₂) × Y₂ => f (φ₁ (a, r.1.1), φ₂ (r.1.2, r.2))) (by fun_prop)
  exact this.aemeasurable
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] {mH : MeasurableSpace H} [BorelSpace H] {N : Subgroup H}
theorem cmp {mN : MeasurableSpace N} [BorelSpace N] (hN : IsClosed (N : Set H)) (μ μ' : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (l l' : Measure N) [l.IsHaarMeasure] [l'.IsHaarMeasure] [l.IsMulRightInvariant] (ν P : Measure H)
    (hν : ∀ f : H → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l ∂ν)
    (hP : ∀ f : H → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μ' = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l' ∂P) :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧ ∀ F : H → ℝ≥0∞, Measurable F → (∀ u ∈ N, ∀ g, F (u * g) = F g) →
      ∫⁻ g, F g ∂ν = κ * ∫⁻ g, F g ∂P := by
  obtain rfl : mN = Subtype.instMeasurableSpace :=
    (BorelSpace.measurable_eq (α := N)).trans (Subtype.borelSpace (N : Set H)).measurable_eq.symm
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup hN
  have : SecondCountableTopology N := inferInstance
  obtain ⟨β, b1, b2⟩ := WhittakerFunctionals.inBruhat H N hN l inferInstance inferInstance
  have mb : Measurable fun h => (β h : ℝ≥0∞) := b1.measurable.coe_nnreal_ennreal
  obtain ⟨a, a0, ea⟩ := SymplecticTransfer.haar_eq_smul μ μ'
  obtain ⟨b, b0, eb⟩ := SymplecticTransfer.haar_eq_smul l l'
  have b0' : (b : ℝ≥0∞) ≠ 0 := by simpa using b0
  refine ⟨a / b, div_ne_zero a0 b0, fun F mF hi => ?_⟩
  have k1 : ∫⁻ g, (β g : ℝ≥0∞) * F g ∂μ = ∫⁻ g, F g ∂ν := RankinSelbergTheory.L1.sec_lint hν mb mF b2 hi
  have k2 : ∫⁻ g, (b : ℝ≥0∞) * (β g : ℝ≥0∞) * F g ∂μ' = ∫⁻ g, F g ∂P := RankinSelbergTheory.L1.sec_lint (b := fun g => (b : ℝ≥0∞) * (β g : ℝ≥0∞)) hP (mb.const_mul _) mF
    (fun x => by
      have := b2 x
      rw [eb, lintegral_smul_measure] at this
      rw [lintegral_const_mul _ (by fun_prop)]
      simpa [ENNReal.smul_def] using this) hi
  have k3 : ∫⁻ g, (β g : ℝ≥0∞) * F g ∂μ = a * ∫⁻ g, (β g : ℝ≥0∞) * F g ∂μ' := by
    rw [ea, lintegral_smul_measure]; rfl
  simp_rw [mul_assoc] at k2
  rw [lintegral_const_mul (b : ℝ≥0∞) (show Measurable fun g => (β g : ℝ≥0∞) * F g from mb.mul mF)] at k2
  rw [← k1, k3, ← k2, ← mul_assoc]
  congr 1
  rw [ENNReal.coe_div b0, ENNReal.div_mul_cancel b0' ENNReal.coe_ne_top]
variable (N) in
@[instance_reducible] def mI : MeasurableSpace H where
  MeasurableSet' := fun s => MeasurableSet s ∧ ∀ u ∈ N, ∀ g, u * g ∈ s ↔ g ∈ s
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl := fun s hs => ⟨hs.1.compl, fun u hu g => not_congr (hs.2 u hu g)⟩
  measurableSet_iUnion := fun f hf => ⟨MeasurableSet.iUnion fun i => (hf i).1, fun u hu g => by
    simp only [mem_iUnion]; exact exists_congr fun i => (hf i).2 u hu g⟩
theorem trim_int {ν P : Measure H} {κ : ℝ≥0} (k0 : κ ≠ 0) (h : ∀ F : H → ℝ≥0∞, Measurable F → (∀ u ∈ N, ∀ g, F (u * g) = F g) →
      ∫⁻ g, F g ∂ν = κ * ∫⁻ g, F g ∂P) {Φ : H → ℂ} (mΦ : Measurable Φ) (hi : ∀ u ∈ N, ∀ g, Φ (u * g) = Φ g) :
    ∫ g, Φ g ∂ν = (κ : ℝ) • ∫ g, Φ g ∂P ∧ (Integrable Φ P → Integrable Φ ν) := by
  have hm : mI (mH := mH) N ≤ mH := fun s hs => hs.1
  have et : ν.trim hm = (κ : ℝ≥0∞) • P.trim hm := by
    refine @Measure.ext _ (mI (mH := mH) N) _ _ fun s hs => ?_
    have ms : MeasurableSet s := hm s hs
    have k := h (s.indicator 1) (measurable_one.indicator ms) fun u hu g => by
      by_cases e : g ∈ s
      · rw [indicator_of_mem e, indicator_of_mem ((hs.2 u hu g).2 e)]; rfl
      · rw [indicator_of_notMem e, indicator_of_notMem (fun c => e ((hs.2 u hu g).1 c))]
    rw [lintegral_indicator_one ms, lintegral_indicator_one ms] at k
    rw [trim_measurableSet_eq hm hs]
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [trim_measurableSet_eq hm hs, k]
  have sΦ : StronglyMeasurable[mI (mH := mH) N] Φ := by
    have : Measurable[mI (mH := mH) N] Φ := fun t ht => ⟨mΦ ht, fun u hu g => by simp only [mem_preimage, hi u hu]⟩
    exact this.stronglyMeasurable
  refine ⟨?_, fun c => ?_⟩
  · rw [integral_trim hm sΦ, et, integral_smul_measure, ← integral_trim hm sΦ]
    simp
  · have := (c.trim hm sΦ).smul_measure (c := (κ : ℝ≥0∞)) ENNReal.coe_ne_top
    rw [← et] at this
    exact integrable_of_integrable_trim hm this
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem unipotentOfCoordinates_eq₃ (Y : NP n → 𝕜) : uN Y = uG Y := by
  refine Units.ext ((toGL_val ?_).trans ?_)
  rotate_left
  · ext a c
    simp only [unitriangularOf_val, of_apply, Matrix.add_apply, sU, one_apply]
    by_cases h : a < c
    · simp [h, h.ne]
    · simp [h]
  · convert (uG Y).isUnit using 1
    ext a c
    simp only [unitriangularOf_val, of_apply, Matrix.add_apply, sU, one_apply]
    by_cases h : a < c
    · simp [h, h.ne]
    · simp [h]
theorem continuous_unipotentOfCoordinates₃ : Continuous (uN : (NP n → 𝕜) → G 𝕜 n) := by
  rw [show (uN : (NP n → 𝕜) → G 𝕜 n) = uG from funext unipotentOfCoordinates_eq₃]; exact continuous_unitriangularOf
theorem vol_cmp {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V]
    [SecondCountableTopology V] [T2Space V] {m₁ m₂ : MeasurableSpace V} (b₁ : @BorelSpace V _ m₁) (b₂ : @BorelSpace V _ m₂)
    (v₁ : @Measure V m₁) (v₂ : @Measure V m₂) (h₁ : @Measure.IsAddHaarMeasure V _ _ m₁ v₁) (h₂ : @Measure.IsAddHaarMeasure V _ _ m₂ v₂) :
    ∃ s : ℝ≥0, s ≠ 0 ∧ ∀ f : V → ℝ≥0∞, ∫⁻ y, f y ∂v₁ = s * ∫⁻ y, f y ∂v₂ := by
  obtain rfl : m₁ = m₂ := b₁.measurable_eq.trans b₂.measurable_eq.symm
  have e := Measure.isAddLeftInvariant_eq_smul v₁ v₂
  refine ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure v₁ v₂).ne', fun f => ?_⟩
  conv_lhs => rw [e]
  rw [lintegral_smul_measure]; rfl
theorem volH : (volume : Measure (NP n → 𝕜)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
instance μG_haar : (μG 𝕜 n).IsHaarMeasure := by unfold μG; infer_instance
theorem loc (hI : IwasawaMeasureFormula) {mV : MeasurableSpace (NP n → 𝕜)} [bV : BorelSpace (NP n → 𝕜)] (w : Measure (NP n → 𝕜)) [hw : w.IsAddHaarMeasure] :
    SigmaFinite (νS 𝕜 n) ∧ ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ c⁻¹ • μG 𝕜 n = ((νS 𝕜 n).prod w).map fun p => uN p.2 * p.1 := by
  obtain ⟨sf, ⟨c, c0, c1, h⟩, -⟩ := hI 𝕜 n
  obtain ⟨s, s0, hs⟩ := vol_cmp Pi.borelSpace bV (@volume (NP n → 𝕜) _) w volH hw
  have s0' : (s : ℝ≥0∞) ≠ 0 := by simpa using s0
  have mT : Measurable fun p : G 𝕜 n × (NP n → 𝕜) => uN p.2 * p.1 :=
    ((continuous_unipotentOfCoordinates₃.comp continuous_snd).mul continuous_fst).measurable
  have h' : ∀ f : G 𝕜 n → ℝ≥0∞, Measurable f → ∫⁻ g, f g ∂μG 𝕜 n =
      (c * s) * ∫⁻ x, ∫⁻ Y, f (uN Y * x) ∂w ∂νS 𝕜 n := fun f mf => by
    rw [h f mf]
    simp_rw [hs]
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' (f := fun p : G 𝕜 n × (NP n → 𝕜) => f (uN p.2 * p.1)) (mf.comp mT)), mul_assoc]
  have w0 : w ≠ 0 := fun e => by
    have := isOpen_univ.measure_pos w (univ_nonempty (α := NP n → 𝕜))
    simp [e] at this
  have cs0 : c * s ≠ 0 := by simp [c0, s0]
  have cs1 : c * s ≠ ∞ := ENNReal.mul_ne_top c1 ENNReal.coe_ne_top
  exact ⟨sigmaFinite_of_lintegral_eq_iterated (μG 𝕜 n) (νS 𝕜 n) w w0 mT cs0 h', c * s, cs0, cs1, mu_eq _ _ w mT cs0 cs1 h'⟩
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison
section A
variable {L₁ L₂ V₁ V₂ ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [Group L₁] [Group L₂] [TopologicalSpace L₁] [TopologicalSpace L₂]
  [MeasurableSpace L₁] [MeasurableSpace L₂] [MeasurableSpace V₁] [MeasurableSpace V₂] [MeasurableMul L₁] [MeasurableMul L₂]
theorem quotient_integral_formula_pi_prod (μ₁ : Measure L₁) (μ₂ : Measure L₂) [μ₁.IsHaarMeasure] [μ₂.IsHaarMeasure] [SigmaFinite μ₁] [SigmaFinite μ₂]
    (ν₁ : Measure L₁) (ν₂ : Measure L₂) (w₁ : Measure V₁) (w₂ : Measure V₂) [SigmaFinite ν₁] [SigmaFinite ν₂] [SigmaFinite w₁]
    [SigmaFinite w₂] {T₁ : L₁ × V₁ → L₁} {T₂ : L₂ × V₂ → L₂} (m₁ : Measurable T₁) (m₂ : Measurable T₂)
    (e₁ : μ₁ = (ν₁.prod w₁).map T₁) (e₂ : μ₂ = (ν₂.prod w₂).map T₂) :
    ∃ μ' : Measure ((ι₁ → L₁) × (ι₂ → L₂)), μ'.IsHaarMeasure ∧ ∀ f : (ι₁ → L₁) × (ι₂ → L₂) → ℝ≥0∞, Measurable f →
      ∫⁻ z, f z ∂μ' = ∫⁻ x, ∫⁻ y, f (fun i => T₁ (x.1 i, y.1 i), fun i => T₂ (x.2 i, y.2 i))
        ∂((Measure.pi fun _ : ι₁ => w₁).prod (Measure.pi fun _ : ι₂ => w₂))
        ∂((Measure.pi fun _ : ι₁ => ν₁).prod (Measure.pi fun _ : ι₂ => ν₂)) := by
  refine ⟨(Measure.pi fun _ : ι₁ => μ₁).prod (Measure.pi fun _ : ι₂ => μ₂), inferInstance, fun f mf => ?_⟩
  have a₁ : (Measure.pi fun _ : ι₁ => μ₁) = ((Measure.pi fun _ : ι₁ => ν₁).prod (Measure.pi fun _ : ι₁ => w₁)).map
      (fun p i => T₁ (p.1 i, p.2 i)) := by
    subst e₁; exact pi_split ν₁ w₁ m₁
  have a₂ : (Measure.pi fun _ : ι₂ => μ₂) = ((Measure.pi fun _ : ι₂ => ν₂).prod (Measure.pi fun _ : ι₂ => w₂)).map
      (fun p i => T₂ (p.1 i, p.2 i)) := by
    subst e₂; exact pi_split ν₂ w₂ m₂
  rw [a₁, a₂]
  exact prod_split _ _ _ _ (by fun_prop) (by fun_prop) f mf
end A
theorem borel_eq {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [SecondCountableTopology A] [SecondCountableTopology B]
    {mA : MeasurableSpace A} {mB : MeasurableSpace B} [BorelSpace A] [BorelSpace B] {m : MeasurableSpace (A × B)} (h : @BorelSpace (A × B) _ m) :
    m = @Prod.instMeasurableSpace A B mA mB :=
  h.measurable_eq.trans (Prod.borelSpace (α := A) (β := B)).measurable_eq.symm
theorem meas_of {H : Type} [TopologicalSpace H] {m : MeasurableSpace H} (hb : @BorelSpace H _ m) {Φ : H → ℂ} (c : Continuous Φ) :
    Measurable[m] Φ := c.measurable
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem key (hI : IwasawaMeasureFormula) {m : MeasurableSpace (RankinSelbergTheory.ArchimedeanGL₃ K n)} (hb : @BorelSpace (RankinSelbergTheory.ArchimedeanGL₃ K n) _ m) (ν μ : @Measure (RankinSelbergTheory.ArchimedeanGL₃ K n) m) (l : Measure (RankinSelbergTheory.ArchUnipotent K n))
    (hμ : @Measure.IsHaarMeasure _ _ _ m μ) [hl : l.IsHaarMeasure]
    (hν : ∀ f : RankinSelbergTheory.ArchimedeanGL₃ K n → ℝ≥0∞, Measurable[m] f → ∫⁻ g, f g ∂μ = ∫⁻ x, ∫⁻ u, f (u.1 * x) ∂l ∂ν) :
    ∃ κ : ℝ≥0, κ ≠ 0 ∧ ∀ Φ : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ, Continuous Φ → (∀ u, IsArchimedeanUnitriangular u → ∀ g, Φ (u * g) = Φ g) →
      ∫ g, Φ g ∂ν = (κ : ℝ) • ∫ g, Φ g ∂((Measure.pi fun _ : RP K => νS ℝ n).prod (Measure.pi fun _ : CP K => νS ℂ n)) ∧
      (Integrable Φ ((Measure.pi fun _ : RP K => νS ℝ n).prod (Measure.pi fun _ : CP K => νS ℂ n)) → Integrable Φ ν) := by
  obtain rfl := borel_eq (A := RP K → G ℝ n) (B := CP K → G ℂ n) (mA := MeasurableSpace.pi) (mB := MeasurableSpace.pi) hb
  have := RankinSelbergTheory.L1.archimedeanUnipotent_haar_isMulRightInvariant l
  obtain ⟨s₁, c₁, c₁0, c₁1, e₁⟩ := QuotientMeasureComparison.loc (𝕜 := ℝ) (n := n) hI (volume : Measure (AboveDiagonalIndex₃ n → ℝ))
  obtain ⟨s₂, c₂, c₂0, c₂1, e₂⟩ := QuotientMeasureComparison.loc (𝕜 := ℂ) (n := n) hI (volume : Measure (AboveDiagonalIndex₃ n → ℂ))
  have := Measure.IsHaarMeasure.smul (μG ℝ n) (ENNReal.inv_ne_zero.2 c₁1) (ENNReal.inv_ne_top.2 c₁0)
  have := Measure.IsHaarMeasure.smul (μG ℂ n) (ENNReal.inv_ne_zero.2 c₂1) (ENNReal.inv_ne_top.2 c₂0)
  have mT₁ : Measurable fun p : G ℝ n × (AboveDiagonalIndex₃ n → ℝ) => uN p.2 * p.1 := ((continuous_unipotentOfCoordinates₃.comp continuous_snd).mul continuous_fst).measurable
  have mT₂ : Measurable fun p : G ℂ n × (AboveDiagonalIndex₃ n → ℂ) => uN p.2 * p.1 := ((continuous_unipotentOfCoordinates₃.comp continuous_snd).mul continuous_fst).measurable
  obtain ⟨μ', hμ', q⟩ := quotient_integral_formula_pi_prod (ι₁ := RP K) (ι₂ := CP K) _ _ _ _ _ _ mT₁ mT₂ e₁ e₂
  obtain ⟨κ, k0, h⟩ := cmp (N := RankinSelbergTheory.ArchUnipotent K n) RankinSelbergTheory.L1.isClosed_archimedeanUnipotent μ μ' l (lY K n) ν
    ((Measure.pi fun _ : RP K => νS ℝ n).prod (Measure.pi fun _ : CP K => νS ℂ n)) hν (fun f mf => by
      rw [q f mf]
      refine lintegral_congr fun x => ?_
      rw [lintegral_unipotentCoordinateMeasure (fun u => f (u.1 * x))]
      refine lintegral_congr fun y => ?_
      congr 1
      exact Prod.ext (funext fun w => by
        show uN (y.1 w) * x.1 w = uG (y.1 w) * x.1 w
        rw [unipotentOfCoordinates_eq₃]) (funext fun w => by
        show uN (y.2 w) * x.2 w = uG (y.2 w) * x.2 w
        rw [unipotentOfCoordinates_eq₃]))
  refine ⟨κ, k0, fun Φ cΦ hi => ?_⟩
  exact trim_int k0 h (meas_of hb cΦ) fun u hu g => hi u (RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.1 hu) g
theorem asmMe : MeasureComparisonOfIwasawa := by
  intro hI K _ _ n ν hν
  obtain ⟨sf, μ, l, hμ, hl, q⟩ := hν
  obtain ⟨κ, k0, h⟩ := key hI inferInstance ν μ l hμ q
  have s₁ := (QuotientMeasureComparison.loc (𝕜 := ℝ) (n := n) hI (volume : Measure (AboveDiagonalIndex₃ n → ℝ))).1
  have s₂ := (QuotientMeasureComparison.loc (𝕜 := ℂ) (n := n) hI (volume : Measure (AboveDiagonalIndex₃ n → ℂ))).1
  refine ⟨((κ : ℝ) : ℂ), fun F F' hF hF' => ?_⟩
  have cΦ : Continuous fun g : RankinSelbergTheory.ArchimedeanGL₃ K n => (∏ w, F w (g.1 w)) * ∏ w, F' w (g.2 w) :=
    (continuous_finsetProd _ fun w _ => (hF w).1.comp ((continuous_apply w).comp continuous_fst)).mul
      (continuous_finsetProd _ fun w _ => (hF' w).1.comp ((continuous_apply w).comp continuous_snd))
  have iΦ : ∀ u, IsArchimedeanUnitriangular u → ∀ g : RankinSelbergTheory.ArchimedeanGL₃ K n, (∏ w, F w ((u * g).1 w)) * ∏ w, F' w ((u * g).2 w) =
      (∏ w, F w (g.1 w)) * ∏ w, F' w (g.2 w) := fun u hu g => by
    have e1 : ∀ w, F w ((u * g).1 w) = F w (g.1 w) := fun w => (hF w).2 _ (hu.1 w) _
    have e2 : ∀ w, F' w ((u * g).2 w) = F' w (g.2 w) := fun w => (hF' w).2 _ (hu.2 w) _
    simp only [e1, e2]
  obtain ⟨i1, i2⟩ := h _ cΦ iΦ
  refine ⟨?_, fun a b => i2 ((Integrable.fintype_prod a).mul_prod (Integrable.fintype_prod b))⟩
  rw [i1, integral_prod_mul (fun x : RP K → G ℝ n => ∏ w, F w (x w)) (fun x : CP K → G ℂ n => ∏ w, F' w (x w)),
    integral_fintype_prod_eq_prod F, integral_fintype_prod_eq_prod F', Complex.real_smul]
end ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison
end
end
