import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.LevelData
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.AdelicInvolution
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Defs
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.ParabolicSupport
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.BlockDegree
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Folding
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.FiniteDifferences
section
open MeasureTheory MeasureTheory.Measure Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
section sw
variable {X : Type} [Group X] [MeasurableSpace X] [MeasurableMul X]
theorem lintegral_mul_tsum_swap (Γ : Subgroup X) [Countable Γ] (m : Measure X) [m.IsMulLeftInvariant]
    {a b : X → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ x, a x * ∑' γ : Γ, b (γ.1 * x) ∂m = ∫⁻ x, b x * ∑' γ : Γ, a (γ.1⁻¹ * x) ∂m := by
  have h1 : ∀ γ : Γ, Measurable fun x => a x * b (γ.1 * x) := fun γ => ha.mul (hb.comp (measurable_const_mul _))
  have h2 : ∀ γ : Γ, Measurable fun x => b x * a (γ.1⁻¹ * x) := fun γ => hb.mul (ha.comp (measurable_const_mul _))
  simp_rw [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum fun γ => (h1 γ).aemeasurable, lintegral_tsum fun γ => (h2 γ).aemeasurable]
  refine tsum_congr fun γ => ?_
  rw [← lintegral_mul_left_eq_self (fun x => b x * a (γ.1⁻¹ * x)) γ.1]
  simp [mul_comm]
theorem tsum_inv' (Γ : Subgroup X) (b : X → ℝ≥0∞) (x : X) : ∑' γ : Γ, b (γ.1⁻¹ * x) = ∑' γ : Γ, b (γ.1 * x) :=
  (Equiv.inv Γ).tsum_eq fun γ => b (γ.1 * x)
theorem wt_eq (Γ : Subgroup X) [Countable Γ] (m : Measure X) [m.IsMulLeftInvariant]
    {v w : X → ℝ≥0∞} (hv : Measurable v) (hw : Measurable w) (sv : ∀ x, ∑' γ : Γ, v (γ.1 * x) = 1)
    (sw : ∀ x, ∑' γ : Γ, w (γ.1 * x) = 1) : ∫⁻ x, v x ∂m = ∫⁻ x, w x ∂m := by
  have := lintegral_mul_tsum_swap Γ m hv hw
  simpa [sw, tsum_inv', sv] using this
theorem wt_fold (Γ : Subgroup X) [Countable Γ] (m : Measure X) [m.IsMulLeftInvariant]
    {F A α : X → ℝ≥0∞} (hF : Measurable F) (hA : Measurable A) (hα : Measurable α) (C : ℝ≥0∞)
    (iF : ∀ γ : Γ, ∀ x, F (γ.1 * x) = F x) (sA : ∀ x, ∑' γ : Γ, A (γ.1 * x) = C)
    (sα : ∀ x, ∑' γ : Γ, α (γ.1 * x) = 1) : ∫⁻ x, F x * A x ∂m = C * ∫⁻ x, α x * F x ∂m := by
  have h := lintegral_mul_tsum_swap Γ m (hF.mul hA) hα
  have e : ∀ x, ∑' γ : Γ, F (γ.1⁻¹ * x) * A (γ.1⁻¹ * x) = F x * C := fun x => by
    have : ∀ γ : Γ, F (γ.1⁻¹ * x) = F x := fun γ => by simpa using iF γ⁻¹ x
    simp_rw [this, ENNReal.tsum_mul_left, tsum_inv', sA]
  simp only [sα, mul_one, Pi.mul_apply, e] at h
  rw [h]
  simp_rw [show ∀ x, α x * (F x * C) = C * (α x * F x) from fun x => by ring]
  exact lintegral_const_mul C (hα.mul hF)
end sw
section avg
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]
  [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [CompactSpace K]
theorem lintegral_eq_lintegral_average (ι : K →* G) (hι : Continuous ι) (μ : Measure G) [μ.IsHaarMeasure] (κ : Measure K)
    [IsProbabilityMeasure κ] {φ : G → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ g, φ g ∂μ = ∫⁻ g, ∫⁻ k, φ (g * ι k) ∂κ ∂μ := by
  have hr : ∀ k, ∫⁻ g, φ (g * ι k) ∂μ = ∫⁻ g, φ g ∂μ := fun k => by
    have hc : IsCompact ((ι.range : Subgroup G) : Set G) := by
      simpa using isCompact_range hι
    have h1 := WhittakerFunctionals.mod_compact hc (k := ι k) ⟨k, rfl⟩
    have h2 := (SymplecticTransfer.mod_eq_one_iff μ (ι k)).1 h1
    conv_rhs => rw [← h2]
    rw [lintegral_map hφ (measurable_mul_const _)]
  have hm : Measurable fun p : G × K => φ (p.1 * ι p.2) :=
    hφ.comp (continuous_fst.mul (hι.comp continuous_snd)).measurable
  haveI : SFinite μ := inferInstance
  rw [lintegral_lintegral_swap hm.aemeasurable]
  simp_rw [hr]
  simp
end avg
section rho
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
structure IsIwasawaGroupData (G N L P Kc : Subgroup H) : Prop where
  cG : IsClosed (G : Set H)
  cN : IsClosed (N : Set H)
  cL : IsClosed (L : Set H)
  cP : IsClosed (P : Set H)
  kc : IsCompact (Kc : Set H)
  CompactLeGroup : Kc ≤ G
  PG : P ≤ G
  NP : N ≤ P
  LeviLeParabolic : L ≤ P
  nor : ∀ l ∈ L, ∀ n ∈ N, l⁻¹ * n * l ∈ N
  eP : ∃ e : ↥N × ↥L ≃ₜ ↥P, ∀ p, (e p).1 = p.1.1 * p.2.1
  keyK : ∀ x ∈ Kc ⊓ P, ∃ n ∈ N, ∃ l ∈ Kc ⊓ L, x = n * l
variable {G N L P Kc : Subgroup H}
theorem lcS {S : Subgroup H} (h : IsClosed (S : Set H)) : LocallyCompactSpace S :=
  h.isClosedEmbedding_subtypeVal.locallyCompactSpace
theorem compactSpace_subgroup_of_isCompact {S : Subgroup H} (h : IsCompact (S : Set H)) : CompactSpace S :=
  isCompact_iff_compactSpace.1 h
abbrev dI (Kc P : Subgroup H) : ↥(Kc ⊓ P) →* ↥P := Subgroup.inclusion inf_le_right
theorem continuous_infInclusion : Continuous (dI Kc P) := continuous_subtype_val.subtype_mk _
def averagedPushforwardMeasure (μ : Measure G) (κ : Measure ↥(Kc ⊓ P)) (bt : G → P) : Measure P :=
  (μ.prod κ).map fun p => bt p.1 * dI Kc P p.2
def IsIwasawaPart (bt : G → P) (Kc : Subgroup H) : Prop := Measurable bt ∧ ∀ g : G, ((bt g : H))⁻¹ * g ∈ Kc
theorem lint_rho (μ : Measure G) [SFinite μ] (κ : Measure ↥(Kc ⊓ P)) [SFinite κ] {bt : G → P} (hb : Measurable bt)
    {u : P → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, u x ∂(averagedPushforwardMeasure μ κ bt) = ∫⁻ g, ∫⁻ d, u (bt g * dI Kc P d) ∂κ ∂μ := by
  have hm : Measurable fun p : G × ↥(Kc ⊓ P) => bt p.1 * dI Kc P p.2 :=
    (hb.comp measurable_fst).mul (continuous_infInclusion.measurable.comp measurable_snd)
  rw [averagedPushforwardMeasure, lintegral_map hu hm]
  exact lintegral_prod (fun p : G × ↥(Kc ⊓ P) => u (bt p.1 * dI Kc P p.2)) (hu.comp hm).aemeasurable
theorem coset_D {x y : P} (h : (x : H)⁻¹ * y ∈ Kc) : ∃ c : ↥(Kc ⊓ P), y = x * dI Kc P c :=
  ⟨⟨(x : H)⁻¹ * y, h, P.mul_mem (P.inv_mem x.2) y.2⟩, Subtype.ext (by simp)⟩
theorem avg_inv (κ : Measure ↥(Kc ⊓ P)) [κ.IsMulLeftInvariant] {v : P → ℝ≥0∞} (hv : Measurable v) (x : P) (c : ↥(Kc ⊓ P)) :
    ∫⁻ d, v (x * dI Kc P c * dI Kc P d) ∂κ = ∫⁻ d, v (x * dI Kc P d) ∂κ := by
  have := lintegral_mul_left_eq_self (μ := κ) (fun d => v (x * dI Kc P d)) c
  simpa [mul_assoc] using this
theorem ind_meas {X : Type} [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A) :
    Measurable (A.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hA
theorem rho_indep (μ : Measure G) [SFinite μ] (κ : Measure ↥(Kc ⊓ P)) [IsProbabilityMeasure κ] [κ.IsMulLeftInvariant]
    {bt bt' : G → P} (hb : IsIwasawaPart bt Kc) (hb' : IsIwasawaPart bt' Kc) : averagedPushforwardMeasure μ κ bt = averagedPushforwardMeasure μ κ bt' := by
  ext A hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA, lint_rho μ κ hb.1 (ind_meas hA),
    lint_rho μ κ hb'.1 (ind_meas hA)]
  refine lintegral_congr fun g => ?_
  have h : ((bt' g : H))⁻¹ * bt g ∈ Kc := by
    have := Kc.mul_mem (hb'.2 g) (Kc.inv_mem (hb.2 g))
    simpa [mul_assoc] using this
  obtain ⟨c, hc⟩ := coset_D h
  rw [hc]
  exact avg_inv κ (ind_meas hA) _ c
theorem rho_left (hPG : P ≤ G) (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] (κ : Measure ↥(Kc ⊓ P))
    [IsProbabilityMeasure κ] [κ.IsMulLeftInvariant] {bt : G → P} (hb : IsIwasawaPart bt Kc) :
    (averagedPushforwardMeasure μ κ bt).IsMulLeftInvariant := by
  refine ⟨fun p => ?_⟩
  ext A hA
  have hm : Measurable fun x : P => p * x := measurable_const_mul p
  rw [map_apply hm hA, ← lintegral_indicator_one (hm hA), ← lintegral_indicator_one hA,
    lint_rho μ κ hb.1 (ind_meas (hm hA)), lint_rho μ κ hb.1 (ind_meas hA)]
  let pG : G := ⟨p.1, hPG p.2⟩
  rw [← lintegral_mul_left_eq_self (fun g => ∫⁻ d, A.indicator 1 (bt g * dI Kc P d) ∂κ) pG]
  refine lintegral_congr fun g => ?_
  have h : ((p * bt g : P) : H)⁻¹ * bt (pG * g) ∈ Kc := by
    have := Kc.mul_mem (hb.2 g) (Kc.inv_mem (hb.2 (pG * g)))
    simpa [mul_assoc, pG] using this
  obtain ⟨c, hc⟩ := coset_D h
  rw [hc, avg_inv κ (ind_meas hA) _ c]
  refine lintegral_congr fun d => ?_
  rw [mul_assoc p]
  rfl
theorem rho_fin (S : IsIwasawaGroupData G N L P Kc) (μ : Measure G) [SFinite μ] [IsFiniteMeasureOnCompacts μ] (κ : Measure ↥(Kc ⊓ P))
    [IsProbabilityMeasure κ] {bt : G → P} (hb : IsIwasawaPart bt Kc) : IsFiniteMeasureOnCompacts (averagedPushforwardMeasure μ κ bt) := by
  refine ⟨fun A hA => ?_⟩
  have hAc : IsClosed A := hA.isClosed
  let T : Set H := ((Subtype.val '' A) * (Kc : Set H)) * (Kc : Set H)
  have hT : IsCompact T := ((hA.image continuous_subtype_val).mul S.kc).mul S.kc
  have hC : IsCompact (Subtype.val ⁻¹' T : Set G) := S.cG.isClosedEmbedding_subtypeVal.isCompact_preimage hT
  have hm : Measurable fun p : G × ↥(Kc ⊓ P) => bt p.1 * dI Kc P p.2 :=
    (hb.1.comp measurable_fst).mul (continuous_infInclusion.measurable.comp measurable_snd)
  rw [averagedPushforwardMeasure, map_apply hm hAc.measurableSet]
  have hsub : (fun p : G × ↥(Kc ⊓ P) => bt p.1 * dI Kc P p.2) ⁻¹' A ⊆ (Subtype.val ⁻¹' T : Set G) ×ˢ univ := by
    rintro ⟨g, d⟩ hx
    refine ⟨?_, mem_univ _⟩
    refine ⟨_, ⟨_, ⟨_, hx, rfl⟩, _, Kc.inv_mem d.2.1, rfl⟩, _, hb.2 g, ?_⟩
    simp [mul_assoc]
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [prod_prod, measure_univ, mul_one]
  exact hC.measure_lt_top
end rho
end Ct
end C
end TwistedTraceFormula
end
end
section
open MeasureTheory MeasureTheory.Measure Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
variable {G N L P Kc : Subgroup H}
def cjN (S : IsIwasawaGroupData G N L P Kc) (l : L) (n : N) : N := ⟨l.1⁻¹ * n.1 * l.1, S.nor _ l.2 _ n.2⟩
def unipotentLeviMeasure (e : ↥N × ↥L ≃ₜ ↥P) (ν : Measure N) (μ' : Measure L) (d : H → ℝ) : Measure P :=
  (ν.prod (μ'.withDensity fun l => ENNReal.ofReal (d l)⁻¹)).map e
section
variable (e : ↥N × ↥L ≃ₜ ↥P) (he : ∀ p, (e p).1 = p.1.1 * p.2.1) (ν : Measure N) [SFinite ν] (μ' : Measure L) [SFinite μ']
  (d : H → ℝ) (hdm : Measurable fun l : L => d l)
include hdm
theorem wm : Measurable fun l : L => ENNReal.ofReal (d l)⁻¹ := (hdm.inv).ennreal_ofReal
theorem measurable_unipotent_lintegral {u : P → ℝ≥0∞} (hu : Measurable u) : Measurable fun l : L => ∫⁻ n, u (e (n, l)) ∂ν :=
  Measurable.lintegral_prod_left' (hu.comp e.continuous.measurable)
theorem lint_lam {u : P → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ x, u x ∂(unipotentLeviMeasure e ν μ' d) = ∫⁻ l, ENNReal.ofReal (d l)⁻¹ * ∫⁻ n, u (e (n, l)) ∂ν ∂μ' := by
  rw [unipotentLeviMeasure, lintegral_map hu e.continuous.measurable,
    lintegral_prod_symm (fun a => u (e a)) (hu.comp e.continuous.measurable).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (wm d hdm) (measurable_unipotent_lintegral e ν d hdm hu)]
  rfl
variable {e ν μ' d}
variable (S : IsIwasawaGroupData G N L P Kc) (hpos : ∀ l : L, 0 < d l) (hmul : ∀ l l' : L, d (l * l' : L) = d l * d l')
  (hsc : ∀ (l : L) (F : N → ℝ≥0∞), Measurable F → ∫⁻ n, F (cjN S l n) ∂ν = ENNReal.ofReal (d l) * ∫⁻ n, F n ∂ν)
include hpos hmul
theorem d_one : d (1 : L) = 1 := by
  have h := hmul 1 1
  have h0 := hpos 1
  rw [mul_one] at h
  exact (mul_eq_left₀ h0.ne').1 h.symm
theorem d_inv (l : L) : d (l⁻¹ : L) = (d l)⁻¹ := by
  have h := hmul l⁻¹ l
  rw [inv_mul_cancel, d_one hdm hpos hmul] at h
  exact eq_inv_of_mul_eq_one_left h.symm
include he hsc
theorem lintegral_mul_left_unipotentLeviMeasure [ν.IsMulLeftInvariant] [μ'.IsMulLeftInvariant] {u : P → ℝ≥0∞} (hu : Measurable u) (p : P) :
    ∫⁻ x, u (p * x) ∂(unipotentLeviMeasure e ν μ' d) = ∫⁻ x, u x ∂(unipotentLeviMeasure e ν μ' d) := by
  have hup : Measurable fun x : P => u (p * x) := hu.comp (measurable_const_mul p)
  rw [lint_lam e ν μ' d hdm hup, lint_lam e ν μ' d hdm hu]
  obtain ⟨⟨n₀, l₀⟩, rfl⟩ := e.surjective p
  have key : ∀ (n : N) (l : L), e (n₀, l₀) * e (n, l) = e (n₀ * cjN S l₀⁻¹ n, l₀ * l) := fun n l =>
    Subtype.ext (by simp [he, cjN, mul_assoc])
  have inner : ∀ l : L, ∫⁻ n, u (e (n₀, l₀) * e (n, l)) ∂ν =
      ENNReal.ofReal (d (l₀⁻¹ : L)) * ∫⁻ n, u (e (n, l₀ * l)) ∂ν := fun l => by
    simp_rw [key]
    have hF : Measurable fun n : N => u (e (n₀ * n, l₀ * l)) :=
      hu.comp (e.continuous.measurable.comp ((measurable_const_mul n₀).prodMk measurable_const))
    rw [hsc l₀⁻¹ (fun n => u (e (n₀ * n, l₀ * l))) hF,
      lintegral_mul_left_eq_self (fun n => u (e (n, l₀ * l))) n₀]
  simp_rw [inner]
  rw [← lintegral_mul_left_eq_self (fun l : L => ENNReal.ofReal (d l)⁻¹ * ∫⁻ n, u (e (n, l)) ∂ν) l₀]
  refine lintegral_congr fun l => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (hpos l).le), d_inv hdm hpos hmul, hmul, mul_inv, mul_comm (d (l : H))⁻¹]
theorem lam_left [ν.IsMulLeftInvariant] [μ'.IsMulLeftInvariant] : (unipotentLeviMeasure e ν μ' d).IsMulLeftInvariant := by
  refine ⟨fun p => ?_⟩
  ext A hA
  have hm : Measurable fun x : P => p * x := measurable_const_mul p
  rw [map_apply hm hA, ← lintegral_indicator_one (hm hA), ← lintegral_indicator_one hA,
    ← lintegral_mul_left_unipotentLeviMeasure he hdm S hpos hmul hsc (ind_meas hA) p]
  rfl
theorem w_bdd [ν.IsHaarMeasure] {C : Set L} (hC : IsCompact C) : ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ l ∈ C, ENNReal.ofReal (d l)⁻¹ ≤ B := by
  haveI := lcS S.cN
  obtain ⟨S₀, hS, hS1⟩ := exists_compact_mem_nhds (1 : N)
  have hpos0 : ν S₀ ≠ 0 := (measure_pos_of_mem_nhds ν hS1).ne'
  have hfin0 : ν S₀ ≠ ∞ := hS.measure_lt_top.ne
  let T : Set H := ((Subtype.val '' C)⁻¹ * (Subtype.val '' S₀)) * (Subtype.val '' C)
  have hT : IsCompact T := (((hC.image continuous_subtype_val).inv).mul (hS.image continuous_subtype_val)).mul
    (hC.image continuous_subtype_val)
  have hTc : IsCompact (Subtype.val ⁻¹' T : Set N) := S.cN.isClosedEmbedding_subtypeVal.isCompact_preimage hT
  refine ⟨ν (Subtype.val ⁻¹' T : Set N) / ν S₀, ENNReal.div_ne_top hTc.measure_lt_top.ne hpos0, fun l hl => ?_⟩
  have hSm : MeasurableSet S₀ := hS.isClosed.measurableSet
  have h1 := hsc l⁻¹ (S₀.indicator 1) (ind_meas hSm)
  rw [lintegral_indicator_one hSm, d_inv hdm hpos hmul] at h1
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos0) (Or.inl hfin0), ← h1]
  have hsub : ∀ n : N, S₀.indicator (1 : N → ℝ≥0∞) (cjN S l⁻¹ n) ≤ (Subtype.val ⁻¹' T : Set N).indicator 1 n := fun n => by
    by_cases q : cjN S l⁻¹ n ∈ S₀
    · have : n ∈ (Subtype.val ⁻¹' T : Set N) := by
        refine ⟨_, ⟨(l.1)⁻¹, Set.mem_inv.2 ⟨l, hl, by simp⟩, _, ⟨_, q, rfl⟩, rfl⟩, _, ⟨_, hl, rfl⟩, ?_⟩
        simp [cjN, mul_assoc]
      simp [indicator, q, this]
    · simp [indicator, q]
  calc _ ≤ ∫⁻ n, (Subtype.val ⁻¹' T : Set N).indicator 1 n ∂ν := lintegral_mono hsub
    _ = _ := lintegral_indicator_one hTc.isClosed.measurableSet
theorem lam_fin [ν.IsHaarMeasure] [IsFiniteMeasureOnCompacts μ'] : IsFiniteMeasureOnCompacts (unipotentLeviMeasure e ν μ' d) := by
  refine ⟨fun A hA => ?_⟩
  have hAm : MeasurableSet A := hA.isClosed.measurableSet
  have hK : IsCompact (e ⁻¹' A) := e.isClosedEmbedding.isCompact_preimage hA
  have h1 : IsCompact (Prod.fst '' (e ⁻¹' A)) := hK.image continuous_fst
  have h2 : IsCompact (Prod.snd '' (e ⁻¹' A)) := hK.image continuous_snd
  obtain ⟨B, hB, hw⟩ := w_bdd he hdm S hpos hmul hsc h2
  have hm2 := h2.isClosed.measurableSet
  rw [← lintegral_indicator_one hAm, lint_lam e ν μ' d hdm (ind_meas hAm)]
  have hb : ∀ l : L, ENNReal.ofReal (d l)⁻¹ * ∫⁻ n, A.indicator 1 (e (n, l)) ∂ν ≤
      (Prod.snd '' (e ⁻¹' A)).indicator (fun _ => B * ν (Prod.fst '' (e ⁻¹' A))) l := fun l => by
    by_cases q : l ∈ Prod.snd '' (e ⁻¹' A)
    · rw [indicator_of_mem q]
      refine mul_le_mul' (hw l q) ?_
      calc _ ≤ ∫⁻ n, (Prod.fst '' (e ⁻¹' A)).indicator 1 n ∂ν := lintegral_mono fun n => by
            by_cases r : e (n, l) ∈ A
            · have : n ∈ Prod.fst '' (e ⁻¹' A) := ⟨(n, l), r, rfl⟩
              simp [indicator, r, this]
            · simp [indicator, r]
        _ = _ := lintegral_indicator_one h1.isClosed.measurableSet
    · have : ∀ n, A.indicator (1 : P → ℝ≥0∞) (e (n, l)) = 0 := fun n =>
        indicator_of_notMem (show e (n, l) ∉ A from fun r => q ⟨(n, l), r, rfl⟩) _
      simp [this]
  refine lt_of_le_of_lt (lintegral_mono hb) ?_
  rw [lintegral_indicator hm2, setLIntegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hB.lt_top h1.measure_lt_top) h2.measure_lt_top
end
end Ct
end C
end TwistedTraceFormula
end
end
section
open MeasureTheory MeasureTheory.Measure Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
variable {G N L P Kc : Subgroup H}
theorem ex_prob (X : Type) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] : ∃ κ : Measure X, IsProbabilityMeasure κ ∧ κ.IsHaarMeasure := by
  refine ⟨haarMeasure ⊤, ⟨by simpa using haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts X))⟩, inferInstance⟩
theorem uniq {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (ρ l : Measure X) [ρ.IsMulLeftInvariant]
    [l.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts ρ] [IsFiniteMeasureOnCompacts l] (h0 : l ≠ 0) :
    ∃ c : ℝ≥0, ρ = c • l := by
  let l₀ : Measure X := haar
  obtain ⟨a, ea⟩ : ∃ a : ℝ≥0, ρ = a • l₀ := ⟨_, isMulLeftInvariant_eq_smul_of_regular ρ l₀⟩
  obtain ⟨b, eb⟩ : ∃ b : ℝ≥0, l = b • l₀ := ⟨_, isMulLeftInvariant_eq_smul_of_regular l l₀⟩
  have hb : b ≠ 0 := fun q => h0 (by rw [eb, q, zero_smul])
  refine ⟨a / b, ?_⟩
  rw [ea, eb, smul_smul, div_mul_cancel₀ _ hb]
section core
variable (S : IsIwasawaGroupData G N L P Kc) (e : ↥N × ↥L ≃ₜ ↥P) (he : ∀ p, (e p).1 = p.1.1 * p.2.1)
abbrev pG (h : P ≤ G) : ↥P →* ↥G := Subgroup.inclusion h
abbrev kI (h : Kc ≤ G) : ↥Kc →* ↥G := Subgroup.inclusion h
theorem continuous_parabolicInclusion (h : P ≤ G) : Continuous (pG h) := continuous_subtype_val.subtype_mk _
theorem continuous_compactInclusion (h : Kc ≤ G) : Continuous (kI h) := continuous_subtype_val.subtype_mk _
def abar (h : Kc ≤ G) (κ : Measure Kc) (a : G → ℝ≥0∞) (g : G) : ℝ≥0∞ := ∫⁻ k, a (g * kI h k) ∂κ
theorem measurable_abar (h : Kc ≤ G) (κ : Measure Kc) [SFinite κ] {a : G → ℝ≥0∞} (ha : Measurable a) : Measurable (abar h κ a) :=
  Measurable.lintegral_prod_right' (f := fun p : G × Kc => a (p.1 * kI h p.2))
    (ha.comp (continuous_fst.mul ((continuous_compactInclusion h).comp continuous_snd)).measurable)
theorem abar_mul_kI (h : Kc ≤ G) (κ : Measure Kc) [κ.IsMulLeftInvariant] (a : G → ℝ≥0∞) (ha : Measurable a) (g : G) (k : Kc) :
    abar h κ a (g * kI h k) = abar h κ a g := by
  have := lintegral_mul_left_eq_self (μ := κ) (fun k' => a (g * kI h k')) k
  simpa [abar, mul_assoc] using this
include he S
theorem f_D {f : H → ℝ≥0∞} (hN : ∀ n ∈ N, ∀ x ∈ P, f (n * x) = f x) (hK : ∀ k ∈ Kc ⊓ L, ∀ x ∈ P, f (x * k) = f x)
    (x : P) (d : ↥(Kc ⊓ P)) : f ((x * dI Kc P d : P) : H) = f x := by
  obtain ⟨⟨n, l⟩, rfl⟩ := e.surjective x
  obtain ⟨n₁, hn₁, l₁, hl₁, e₁⟩ := S.keyK d.1 d.2
  have hl : l.1 ∈ P := S.LeviLeParabolic l.2
  have h1 : ((e (n, l) * dI Kc P d : P) : H) = n.1 * ((l.1 * n₁ * l.1⁻¹) * (l.1 * l₁)) := by
    simp [he, e₁, mul_assoc]
  have h2 : l.1 * n₁ * l.1⁻¹ ∈ N := by simpa using S.nor _ (L.inv_mem l.2) _ hn₁
  have h3 : l.1 * l₁ ∈ P := P.mul_mem hl (S.LeviLeParabolic hl₁.2)
  rw [h1, hN _ n.2 _ (P.mul_mem (S.NP h2) h3), hN _ h2 _ h3, hK _ hl₁ _ hl, he, hN _ n.2 _ hl]
omit S he in
theorem IsB_exists_mul_kI_eq {bt : G → P} (hb : IsIwasawaPart bt Kc) (h : Kc ≤ G) (g : G) (k : Kc) : ∃ c : ↥(Kc ⊓ P), bt (g * kI h k) = bt g * dI Kc P c := by
  have : ((bt g : H))⁻¹ * bt (g * kI h k) ∈ Kc := by
    have := Kc.mul_mem (Kc.mul_mem (hb.2 g) k.2) (Kc.inv_mem (hb.2 (g * kI h k)))
    simpa [mul_assoc] using this
  exact coset_D this
omit S he in
theorem IsB_exists_pG_eq_mul_kI {bt : G → P} (hb : IsIwasawaPart bt Kc) (h : Kc ≤ G) (hP : P ≤ G) (g : G) : ∃ k : Kc, pG hP (bt g) = g * kI h k := by
  refine ⟨⟨(g : H)⁻¹ * bt g, by simpa using Kc.inv_mem (hb.2 g)⟩, Subtype.ext (by simp)⟩
theorem lintegral_mul_iwasawa_eq [LocallyCompactSpace G] [LocallyCompactSpace N] (μ : Measure G) [μ.IsHaarMeasure] (μ' : Measure L) [SFinite μ'] (ν : Measure N) [SFinite ν]
    (κ : Measure Kc) [IsProbabilityMeasure κ] [κ.IsMulLeftInvariant] (κD : Measure ↥(Kc ⊓ P)) [IsProbabilityMeasure κD]
    (d : H → ℝ) (hdm : Measurable fun l : L => d l) (c : ℝ≥0) {bt : G → P} (hb : IsIwasawaPart bt Kc)
    (hρ : averagedPushforwardMeasure μ κD bt = c • unipotentLeviMeasure e ν μ' d) {a : G → ℝ≥0∞} (ha : Measurable a) {f : H → ℝ≥0∞} (hf : Measurable f)
    (hN : ∀ n ∈ N, ∀ x ∈ P, f (n * x) = f x) (hK : ∀ k ∈ Kc ⊓ L, ∀ x ∈ P, f (x * k) = f x) :
    ∫⁻ g, a g * f (bt g) ∂μ = c * ∫⁻ l : L, ENNReal.ofReal (d l)⁻¹ *
      (f l * ∫⁻ n, abar S.CompactLeGroup κ a (pG S.PG (e (n, l))) ∂ν) ∂μ' := by
  haveI := compactSpace_subgroup_of_isCompact S.kc
  have hfP : Measurable fun x : P => f x := hf.comp measurable_subtype_coe
  have hAb := measurable_abar S.CompactLeGroup κ ha
  let u : P → ℝ≥0∞ := fun x => f x * abar S.CompactLeGroup κ a (pG S.PG x)
  have hu : Measurable u := hfP.mul (hAb.comp (continuous_parabolicInclusion S.PG).measurable)
  have hfb : Measurable fun g => f (bt g) := hfP.comp hb.1
  have s1 : ∀ g, ∫⁻ k, a (g * kI S.CompactLeGroup k) * f (bt (g * kI S.CompactLeGroup k)) ∂κ = u (bt g) := fun g => by
    have h1 : ∀ k, f (bt (g * kI S.CompactLeGroup k)) = f (bt g) := fun k => by
      obtain ⟨c', hc⟩ := IsB_exists_mul_kI_eq hb S.CompactLeGroup g k
      rw [hc, f_D S e he hN hK]
    simp_rw [h1]
    have hak : Measurable fun k => a (g * kI S.CompactLeGroup k) := ha.comp ((measurable_const_mul g).comp (continuous_compactInclusion S.CompactLeGroup).measurable)
    rw [lintegral_mul_const _ hak]
    obtain ⟨k, hk⟩ := IsB_exists_pG_eq_mul_kI hb S.CompactLeGroup S.PG g
    show _ = f (bt g) * abar S.CompactLeGroup κ a (pG S.PG (bt g))
    rw [hk, abar_mul_kI S.CompactLeGroup κ a ha, mul_comm]
    rfl
  have huD : ∀ (x : P) (δ : ↥(Kc ⊓ P)), u (x * dI Kc P δ) = u x := fun x δ => by
    show f _ * abar S.CompactLeGroup κ a _ = f _ * abar S.CompactLeGroup κ a _
    rw [f_D S e he hN hK]
    congr 1
    have : pG S.PG (x * dI Kc P δ) = pG S.PG x * kI S.CompactLeGroup ⟨δ.1, δ.2.1⟩ := Subtype.ext rfl
    rw [this, abar_mul_kI S.CompactLeGroup κ a ha]
  have s2 : ∫⁻ g, u (bt g) ∂μ = ∫⁻ x, u x ∂(averagedPushforwardMeasure μ κD bt) := by
    rw [lint_rho μ κD hb.1 hu]
    refine lintegral_congr fun g => ?_
    simp_rw [huD]
    simp
  have hm0 : Measurable fun g => a g * f (bt g) := ha.mul hfb
  rw [lintegral_eq_lintegral_average (kI S.CompactLeGroup) (continuous_compactInclusion S.CompactLeGroup) μ κ hm0]
  simp_rw [s1]
  rw [s2, hρ, lintegral_smul_measure, lint_lam e ν μ' d hdm hu, ENNReal.smul_def, smul_eq_mul]
  congr 1
  refine lintegral_congr fun l => ?_
  congr 1
  have h2 : ∀ n : N, u (e (n, l)) = f l * abar S.CompactLeGroup κ a (pG S.PG (e (n, l))) := fun n => by
    show f _ * _ = _
    rw [he]
    simp only
    rw [hN _ n.2 _ (S.LeviLeParabolic l.2)]
  simp_rw [h2]
  have hAn : Measurable fun n : N => abar S.CompactLeGroup κ a (pG S.PG (e (n, l))) := hAb.comp ((continuous_parabolicInclusion S.PG).measurable.comp
    (e.continuous.measurable.comp (measurable_id.prodMk measurable_const)))
  exact lintegral_const_mul _ hAn
theorem sum_A [LocallyCompactSpace N] [LocallyCompactSpace G] (ν : Measure N) [ν.IsHaarMeasure] (κ : Measure Kc) [IsProbabilityMeasure κ]
    (d : H → ℝ) (hd : ∀ (l : L) (F : N → ℝ≥0∞), Measurable F → ∫⁻ n, F (cjN S l n) ∂ν = ENNReal.ofReal (d l) * ∫⁻ n, F n ∂ν)
    (ΓQ : Subgroup G) (ΓL : Subgroup L) (ΓN : Subgroup N) [Countable ΓQ] [Countable ΓL] [Countable ΓN]
    (eq : ↥ΓL × ↥ΓN ≃ ↥ΓQ) (hq : ∀ p, ((eq p).1 : H) = p.1.1.1 * p.2.1.1) (hd1 : ∀ γ : ΓL, d γ.1 = 1)
    {a : G → ℝ≥0∞} (ha : Measurable a) (hQ : ∀ g, ∑' σ : ΓQ, a (σ.1 * g) = 1)
    {w₀ : N → ℝ≥0∞} (hw : Measurable w₀) (hN : ∀ n, ∑' η : ΓN, w₀ (η.1 * n) = 1) (l : L) :
    ∑' γ : ΓL, ∫⁻ n, abar S.CompactLeGroup κ a (pG S.PG (e (n, γ.1 * l))) ∂ν = ∫⁻ n, w₀ n ∂ν := by
  haveI := compactSpace_subgroup_of_isCompact S.kc
  have hAb := measurable_abar S.CompactLeGroup κ ha
  have sQ : ∀ g, ∑' σ : ΓQ, abar S.CompactLeGroup κ a (σ.1 * g) = 1 := fun g => by
    simp only [abar]
    have hm : ∀ σ : ΓQ, Measurable fun k => a (σ.1 * g * kI S.CompactLeGroup k) := fun σ =>
      ha.comp ((measurable_const_mul _).comp (continuous_compactInclusion S.CompactLeGroup).measurable)
    rw [← lintegral_tsum fun σ => (hm σ).aemeasurable]
    simp_rw [mul_assoc, hQ]
    simp
  let gL : ΓL → G := fun γ => ⟨γ.1.1, S.PG (S.LeviLeParabolic γ.1.2)⟩
  let gN : ΓN → G := fun η => ⟨η.1.1, S.PG (S.NP η.1.2)⟩
  have sP : ∀ g, ∑' p : ↥ΓL × ↥ΓN, abar S.CompactLeGroup κ a (gL p.1 * gN p.2 * g) = 1 := fun g => by
    rw [← sQ g, ← eq.tsum_eq]
    refine tsum_congr fun p => ?_
    have : gL p.1 * gN p.2 = (eq p).1 := Subtype.ext (hq p).symm
    rw [this]
  let gg : N → G := fun n => pG S.PG (e (n, l))
  have hgg : Measurable gg := (continuous_parabolicInclusion S.PG).measurable.comp (e.continuous.measurable.comp (measurable_id.prodMk measurable_const))
  let W : N → ℝ≥0∞ := fun n => ∑' γ : ΓL, abar S.CompactLeGroup κ a (gL γ * gg n)
  have hmγ : ∀ γ : ΓL, Measurable fun n => abar S.CompactLeGroup κ a (gL γ * gg n) := fun γ =>
    hAb.comp ((measurable_const_mul _).comp hgg)
  have hW : Measurable W := Measurable.tsum hmγ
  have sW : ∀ n, ∑' η : ΓN, W (η.1 * n) = 1 := fun n => by
    have h1 : ∀ η : ΓN, gg (η.1 * n) = gN η * gg n := fun η => Subtype.ext (by simp [gg, gN, he, mul_assoc])
    simp only [W, h1]
    rw [ENNReal.tsum_comm, ← ENNReal.tsum_prod (f := fun (γ : ΓL) (η : ΓN) => abar S.CompactLeGroup κ a (gL γ * (gN η * gg n)))]
    simpa [mul_assoc] using sP (gg n)
  have e1 : ∫⁻ x, W x ∂ν = ∑' γ, ∫⁻ n, abar S.CompactLeGroup κ a (gL γ * gg n) ∂ν := lintegral_tsum fun γ => (hmγ γ).aemeasurable
  rw [← wt_eq ΓN ν hW hw sW hN, e1]
  refine tsum_congr fun γ => ?_
  have h1 := hd γ.1 _ (hmγ γ)
  rw [hd1 γ, ENNReal.ofReal_one, one_mul] at h1
  rw [← h1]
  refine lintegral_congr fun n => ?_
  congr 1
  apply Subtype.ext
  simp [gg, gL, he, cjN, mul_assoc]
omit he in
theorem abstract_iwasawa_formula (μ : Measure G) [μ.IsHaarMeasure] (μ' : Measure L) [μ'.IsHaarMeasure] (ν : Measure N) [ν.IsHaarMeasure]
    (d : H → ℝ) (hdm : Measurable fun l : L => d l) (hpos : ∀ l : L, 0 < d l) (hmul : ∀ l l' : L, d (l * l' : L) = d l * d l')
    (hsc : ∀ (l : L) (F : N → ℝ≥0∞), Measurable F → ∫⁻ n, F (cjN S l n) ∂ν = ENNReal.ofReal (d l) * ∫⁻ n, F n ∂ν)
    (ΓQ : Subgroup G) (ΓL : Subgroup L) (ΓN : Subgroup N) [Countable ΓQ] [Countable ΓL] [Countable ΓN]
    (eq : ↥ΓL × ↥ΓN ≃ ↥ΓQ) (hq : ∀ p, ((eq p).1 : H) = p.1.1.1 * p.2.1.1) (hd1 : ∀ γ : ΓL, d γ.1 = 1)
    {a : G → ℝ≥0∞} (ha : Measurable a) (hQ : ∀ g, ∑' σ : ΓQ, a (σ.1 * g) = 1)
    {a' : L → ℝ≥0∞} (ha' : Measurable a') (hL : ∀ l, ∑' γ : ΓL, a' (γ.1 * l) = 1)
    {w₀ : N → ℝ≥0∞} (hw : Measurable w₀) (hN : ∀ n, ∑' η : ΓN, w₀ (η.1 * n) = 1)
    (hw0 : ∫⁻ n, w₀ n ∂ν ≠ 0) (hwf : ∫⁻ n, w₀ n ∂ν ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ bt : G → P, IsIwasawaPart bt Kc → ∀ f : H → ℝ≥0∞, Measurable f →
      (∀ n ∈ N, ∀ x ∈ P, f (n * x) = f x) → (∀ γ : ΓL, ∀ x ∈ P, f (γ.1 * x) = f x) →
      (∀ k ∈ Kc ⊓ L, ∀ x ∈ P, f (x * k) = f x) →
      ∫⁻ g, a g * f (bt g) ∂μ = C * ∫⁻ l : L, a' l * ENNReal.ofReal (d l)⁻¹ * f l ∂μ' := by
  haveI := lcS S.cG
  haveI := lcS S.cN
  haveI := lcS S.cL
  haveI := lcS S.cP
  haveI := compactSpace_subgroup_of_isCompact S.kc
  have hDc : IsCompact ((Kc ⊓ P : Subgroup H) : Set H) := S.kc.inter_right S.cP
  haveI := compactSpace_subgroup_of_isCompact hDc
  obtain ⟨e, he⟩ := S.eP
  obtain ⟨κ, _, _⟩ := ex_prob Kc
  obtain ⟨κD, _, _⟩ := ex_prob ↥(Kc ⊓ P)
  by_cases h0 : ∃ bt₀ : G → P, IsIwasawaPart bt₀ Kc
  swap
  · exact ⟨1, one_ne_zero, ENNReal.one_ne_top, fun bt hb => absurd ⟨bt, hb⟩ h0⟩
  obtain ⟨bt₀, hb₀⟩ := h0
  haveI := rho_left S.PG μ κD hb₀
  haveI := rho_fin S μ κD hb₀
  haveI := lam_left he hdm S hpos hmul hsc (ν := ν) (μ' := μ')
  haveI := lam_fin he hdm S hpos hmul hsc (ν := ν) (μ' := μ')
  have hl0 : unipotentLeviMeasure e ν μ' d ≠ 0 := fun q => by
    have h1 : (unipotentLeviMeasure e ν μ' d) univ = 0 := by rw [q]; rfl
    rw [← lintegral_one, lint_lam e ν μ' d hdm measurable_const] at h1
    simp only [lintegral_const, one_mul, Pi.one_apply] at h1
    have hm : Measurable fun l : L => ENNReal.ofReal (d l)⁻¹ * ν univ := (wm d hdm).mul_const _
    have h2 := (lintegral_eq_zero_iff hm).1 h1
    have h3 : μ' ≠ 0 := fun r => (IsOpenPosMeasure.open_pos (μ := μ') univ isOpen_univ univ_nonempty) (by simp [r])
    haveI : (ae μ').NeBot := ae_neBot.2 h3
    obtain ⟨l, hl⟩ := h2.exists
    rcases mul_eq_zero.1 hl with r | r
    · exact absurd r (ENNReal.ofReal_pos.2 (inv_pos.2 (hpos l))).ne'
    · exact (IsOpenPosMeasure.open_pos (μ := ν) univ isOpen_univ univ_nonempty) r
  obtain ⟨c, hc⟩ := uniq (averagedPushforwardMeasure μ κD bt₀) (unipotentLeviMeasure e ν μ' d) hl0
  have hc0 : c ≠ 0 := fun q => by
    have h1 : (averagedPushforwardMeasure μ κD bt₀) univ = 0 := by rw [hc, q, zero_smul]; rfl
    rw [← lintegral_one, lint_rho μ κD hb₀.1 measurable_const] at h1
    simp at h1
    exact (IsOpenPosMeasure.open_pos (μ := μ) univ isOpen_univ univ_nonempty) (by simp [h1])
  refine ⟨c * ∫⁻ n, w₀ n ∂ν, mul_ne_zero (by simpa using hc0) hw0, ENNReal.mul_ne_top ENNReal.coe_ne_top hwf,
    fun bt hb f hf fN fΓ fK => ?_⟩
  have hρ : averagedPushforwardMeasure μ κD bt = c • unipotentLeviMeasure e ν μ' d := by rw [rho_indep μ κD hb hb₀, hc]
  rw [lintegral_mul_iwasawa_eq S e he μ μ' ν κ κD d hdm c hb hρ ha hf fN fK, mul_assoc]
  congr 1
  let A : L → ℝ≥0∞ := fun l => ∫⁻ n, abar S.CompactLeGroup κ a (pG S.PG (e (n, l))) ∂ν
  have hA : Measurable A := Measurable.lintegral_prod_left' (f := fun p : N × L => abar S.CompactLeGroup κ a (pG S.PG (e p)))
    ((measurable_abar S.CompactLeGroup κ ha).comp ((continuous_parabolicInclusion S.PG).measurable.comp e.continuous.measurable))
  let F : L → ℝ≥0∞ := fun l => ENNReal.ofReal (d l)⁻¹ * f l
  have hF : Measurable F := (wm d hdm).mul (hf.comp measurable_subtype_coe)
  have iF : ∀ (γ : ΓL) (l : L), F (γ.1 * l) = F l := fun γ l => by
    show ENNReal.ofReal (d (γ.1 * l : L))⁻¹ * f (γ.1 * l : L) = _
    rw [hmul, hd1 γ, one_mul]
    congr 1
    exact fΓ γ _ (S.LeviLeParabolic l.2)
  have := wt_fold ΓL μ' hF hA ha' (∫⁻ n, w₀ n ∂ν) iF (sum_A S e he ν κ d hsc ΓQ ΓL ΓN eq hq hd1 ha hQ hw hN) hL
  simp only [F, A] at this
  simp_rw [mul_assoc] at this ⊢
  exact this
end core
end Ct
end C
end TwistedTraceFormula
end
end
section
open MeasureTheory MeasureTheory.Measure Topology Set
open scoped ENNReal NNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
section w
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
theorem exW (Γ : Subgroup X) [Countable Γ] (ν : Measure X) [ν.IsHaarMeasure] {Q : Set X} (hQ : IsCompact Q)
    (cov : ∀ x, ∃ γ : Γ, γ.1 * x ∈ Q) (disc : ∀ C : Set X, IsCompact C → {γ : Γ | γ.1 ∈ C}.Finite) :
    ∃ w : X → ℝ≥0∞, Measurable w ∧ (∀ x, ∑' γ : Γ, w (γ.1 * x) = 1) ∧ ∫⁻ x, w x ∂ν ≠ 0 ∧ ∫⁻ x, w x ∂ν ≠ ∞ := by
  have hQm : MeasurableSet Q := hQ.isClosed.measurableSet
  let ind : X → ℝ≥0∞ := Q.indicator 1
  have hind : Measurable ind := measurable_one.indicator hQm
  let c : X → ℝ≥0∞ := fun x => ∑' γ : Γ, ind (γ.1 * x)
  have hc : Measurable c := Measurable.tsum fun γ => hind.comp (measurable_const_mul _)
  have c1 : ∀ x, 1 ≤ c x := fun x => by
    obtain ⟨γ, h⟩ := cov x
    calc 1 = ind (γ.1 * x) := by simp [ind, h]
      _ ≤ c x := ENNReal.le_tsum (f := fun γ : Γ => ind (γ.1 * x)) γ
  have c2 : ∀ x, c x ≠ ∞ := fun x => by
    have hF := disc (Q * {x⁻¹}) (hQ.mul isCompact_singleton)
    have : c x = ∑ γ ∈ hF.toFinset, ind (γ.1 * x) := tsum_eq_sum fun γ hγ => by
      have : γ.1 * x ∉ Q := fun q => hγ (hF.mem_toFinset.2 ⟨_, q, _, rfl, by simp⟩)
      simp [ind, this]
    rw [this]
    exact ENNReal.sum_ne_top.2 fun γ _ => by
      by_cases q : γ.1 * x ∈ Q <;> simp [ind, q]
  have c3 : ∀ (η : Γ) x, c (η.1 * x) = c x := fun η x => by
    have := (Equiv.mulRight η).tsum_eq fun γ : Γ => ind (γ.1 * x)
    simpa [c, mul_assoc] using this
  refine ⟨fun x => ind x / c x, hind.div hc, fun x => ?_, ?_, ?_⟩
  · have : ∀ γ : Γ, ind (γ.1 * x) / c (γ.1 * x) = ind (γ.1 * x) * (c x)⁻¹ := fun γ => by
      rw [c3, div_eq_mul_inv]
    simp_rw [this]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_inv_cancel (ne_of_gt (lt_of_lt_of_le one_pos (c1 x))) (c2 x)
  · intro h0
    have hm : Measurable fun x => ind x / c x := hind.div hc
    have h1 := (lintegral_eq_zero_iff hm).1 h0
    have h2 : ν Q = 0 := by
      refine measure_mono_null (t := {x | ¬ (ind x / c x = 0)}) (fun x hx => ?_) h1
      simp [ind, hx, ENNReal.div_eq_zero_iff, c2 x]
    have h3 : ν univ = 0 := by
      have : (univ : Set X) ⊆ ⋃ γ : Γ, (fun x => γ.1 * x) ⁻¹' Q := fun x _ => by
        obtain ⟨γ, h⟩ := cov x
        exact mem_iUnion.2 ⟨γ, h⟩
      refine measure_mono_null this (measure_iUnion_null fun γ => ?_)
      rw [measure_preimage_mul]
      exact h2
    exact (IsOpenPosMeasure.open_pos (μ := ν) univ isOpen_univ univ_nonempty) h3
  · refine ne_of_lt (lt_of_le_of_lt (lintegral_mono (g := ind) fun x => ?_) ?_)
    · exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (c1 x))
    · rw [lintegral_indicator_one hQm]
      exact hQ.measure_lt_top
end w
section m
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
variable {G N L P Kc : Subgroup H}
theorem lintegral_conj_eq_modulus_mul (S : IsIwasawaGroupData G N L P Kc) (ν : Measure N) [ν.IsHaarMeasure] (d : H → ℝ) (l : L) (hp : 0 < d l)
    (hF : ∀ (F : H → ℂ) (l : L), ∫ n : N, F (l.1⁻¹ * n.1 * l.1) ∂ν = d l * ∫ n : N, F n.1 ∂ν)
    (F : N → ℝ≥0∞) (Fm : Measurable F) : ∫⁻ n, F (cjN S l n) ∂ν = ENNReal.ofReal (d l) * ∫⁻ n, F n ∂ν := by
  haveI := lcS S.cN
  let e : N ≃* N :=
    { toFun := cjN S l
      invFun := cjN S l⁻¹
      left_inv := fun n => Subtype.ext (by simp [cjN, mul_assoc])
      right_inv := fun n => Subtype.ext (by simp [cjN, mul_assoc])
      map_mul' := fun a b => Subtype.ext (by simp [cjN, mul_assoc]) }
  have ec : Continuous e := (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk _
  have ec' : Continuous e.symm := (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk _
  haveI : (ν.map e).IsHaarMeasure := e.isHaarMeasure_map ν ec ec'
  have hne : ν ≠ 0 := fun q => (IsOpenPosMeasure.open_pos (μ := ν) univ isOpen_univ univ_nonempty) (by simp [q])
  obtain ⟨t, ht⟩ := uniq (ν.map e) ν hne
  have ecm : Measurable e := ec.measurable
  obtain ⟨S₀, hS, hS1⟩ := exists_compact_mem_nhds (1 : N)
  have hSm : MeasurableSet S₀ := hS.isClosed.measurableSet
  have hpos0 : ν S₀ ≠ 0 := (measure_pos_of_mem_nhds ν hS1).ne'
  have hfin0 : ν S₀ ≠ ∞ := hS.measure_lt_top.ne
  have hinj : Function.Injective (Subtype.val : N → H) := Subtype.val_injective
  let Fc : H → ℂ := (Subtype.val '' S₀).indicator 1
  have f1 : ∀ n : N, Fc n.1 = S₀.indicator 1 n := fun n => by
    by_cases q : n ∈ S₀
    · simp [Fc, q]
    · have : n.1 ∉ Subtype.val '' S₀ := fun ⟨y, hy, e⟩ => q (hinj e ▸ hy)
      simp [Fc, q, this]
  have f2 : ∀ n : N, Fc (l.1⁻¹ * n.1 * l.1) = (e ⁻¹' S₀).indicator 1 n := fun n => f1 (cjN S l n) |>.trans (by
    by_cases q : cjN S l n ∈ S₀
    · have : n ∈ e ⁻¹' S₀ := q
      simp [q, this]
    · have : n ∉ e ⁻¹' S₀ := q
      simp [q, this])
  have h1 := hF Fc l
  simp_rw [f1, f2] at h1
  have gI : ∀ A : Set N, MeasurableSet A → ∫ n, A.indicator (1 : N → ℂ) n ∂ν = ((ν.real A : ℝ) : ℂ) := fun A hA => by
    show ∫ n, A.indicator (fun _ => (1 : ℂ)) n ∂ν = _
    simpa using integral_indicator_const (μ := ν) (1 : ℂ) hA
  rw [gI _ (ecm hSm), gI _ hSm] at h1
  have h1' : ν.real (e ⁻¹' S₀) = d l * ν.real S₀ := by exact_mod_cast h1
  rw [measureReal_def, measureReal_def, ← map_apply ecm hSm, ht] at h1'
  have h2 : (t : ℝ) = d l := by
    simp only [Measure.smul_apply, nnreal_smul_coe_apply, ENNReal.toReal_mul, ENNReal.coe_toReal] at h1'
    have : (ν S₀).toReal ≠ 0 := (ENNReal.toReal_pos hpos0 hfin0).ne'
    exact mul_right_cancel₀ this h1'
  have h3 : ∫⁻ n, F (e n) ∂ν = ∫⁻ n, F n ∂(ν.map e) := (lintegral_map Fm ecm).symm
  show ∫⁻ n, F (e n) ∂ν = _
  rw [h3, ht, lintegral_smul_measure, ← h2, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def, smul_eq_mul]
end m
end Ct
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace LevelDataPolygons
variable {N : ℕ} {I : Finset ℕ}
section mat
variable {R : Type} [CommRing R]
theorem blockUnipotent_mul_of_blockUnipotent {x y : Matrix (Fin N) (Fin N) R} (hx : isBlockUnipotentFor I x) (hy : isBlockUnipotentFor I y) : isBlockUnipotentFor I (x * y) := by
  refine ⟨FundamentalDomainFolding.blockTriangular_mul₂ hx.1 hy.1, fun a b e => ?_⟩
  rw [Matrix.mul_apply]
  have key : ∀ c, x a c * y c b = if c = a then y a b else 0 := by
    intro c
    by_cases h1 : bk I c < bk I a
    · rw [hx.1 a c h1, zero_mul, if_neg fun e' => by rw [e'] at h1; exact lt_irrefl _ h1]
    by_cases h2 : bk I b < bk I c
    · rw [hy.1 c b h2, mul_zero, if_neg fun e' => by rw [e', e] at h2; exact lt_irrefl _ h2]
    have e1 : bk I a = bk I c := by omega
    rw [hx.2 a c e1]
    by_cases e2 : c = a
    · simp [e2]
    · simp [e2, Ne.symm e2]
  simp only [key, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact hy.2 a b e
theorem blockUnipotent_inv_val₂ {g : GL (Fin N) R} (h : isBlockUnipotentFor I g.val) : isBlockUnipotentFor I (g⁻¹).val := by
  refine ⟨FundamentalDomainFolding.blockTriangular_inv h.1, fun a b e => ?_⟩
  have hq := FundamentalDomainFolding.blockTriangular_inv h.1
  have h1 : ((g⁻¹).val * g.val) a b = if a = b then 1 else 0 := by
    rw [← Units.val_mul, inv_mul_cancel]
    exact Matrix.one_apply
  rw [Matrix.mul_apply] at h1
  have key : ∀ c, (g⁻¹).val a c * g.val c b = if c = b then (g⁻¹).val a b else 0 := by
    intro c
    by_cases h2 : bk I c < bk I a
    · rw [hq a c h2, zero_mul, if_neg fun e' => by rw [e', e] at h2; exact lt_irrefl _ h2]
    by_cases h3 : bk I b < bk I c
    · rw [h.1 c b h3, mul_zero, if_neg fun e' => by rw [e'] at h3; exact lt_irrefl _ h3]
    have e1 : bk I c = bk I b := by omega
    rw [h.2 c b e1]
    by_cases e2 : c = b
    · simp [e2]
    · simp [e2]
  simp only [key, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  exact h1
theorem blockUnipotent_matrix_one : isBlockUnipotentFor I (1 : Matrix (Fin N) (Fin N) R) := ⟨FundamentalDomainFolding.blockTriangular_one₂, fun a b _ => Matrix.one_apply⟩
end mat
variable {E : Type} [Field E] [NumberField E]
variable (E) in
def NAs (I : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) where
  carrier := {x | HoldsAtAllPlaces (fun x => isBlockUnipotentFor I x) x}
  mul_mem' {x y} hx hy := ⟨fun w => blockUnipotent_mul_of_blockUnipotent (hx.1 w) (hy.1 w), fun w => blockUnipotent_mul_of_blockUnipotent (hx.2.1 w) (hy.2.1 w), blockUnipotent_mul_of_blockUnipotent hx.2.2 hy.2.2⟩
  one_mem' := ⟨fun w => blockUnipotent_matrix_one, fun w => blockUnipotent_matrix_one, blockUnipotent_matrix_one⟩
  inv_mem' {x} hx := ⟨fun w => blockUnipotent_inv_val₂ (hx.1 w), fun w => blockUnipotent_inv_val₂ (hx.2.1 w), blockUnipotent_inv_val₂ hx.2.2⟩
theorem mem_adelicUnipotentRadical_iff {x : AdelicGeneralLinear E N} : x ∈ AdelicUnipotentRadical₂ E I ↔ HoldsAtAllPlaces (fun x => isBlockUnipotentFor I x) x := by
  have : AdelicUnipotentRadical₂ E (N := N) I = NAs E I := Subgroup.closure_eq (NAs E I)
  rw [this]; rfl
def AgreesWithIdentityOn {R : Type} [Zero R] [One R] (D : Fin N → Fin N → Prop) (x : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ a b, D a b → x a b = if a = b then 1 else 0
theorem isClosed_holdsAtAllPlaces (D : Fin N → Fin N → Prop) : IsClosed {x : AdelicGeneralLinear E N | HoldsAtAllPlaces (fun x => AgreesWithIdentityOn D x) x} := by
  have e : {x : AdelicGeneralLinear E N | HoldsAtAllPlaces (fun x => AgreesWithIdentityOn D x) x} =
      (⋂ w, ⋂ a, ⋂ b, ⋂ _ : D a b, {x : AdelicGeneralLinear E N | (x.1.1 w).val a b = if a = b then 1 else 0}) ∩
      ((⋂ w, ⋂ a, ⋂ b, ⋂ _ : D a b, {x : AdelicGeneralLinear E N | (x.1.2 w).val a b = if a = b then 1 else 0}) ∩
      (⋂ a, ⋂ b, ⋂ _ : D a b, {x : AdelicGeneralLinear E N | x.2.val a b = if a = b then 1 else 0})) := by
    ext x
    simp only [Set.mem_ofPred_eq, HoldsAtAllPlaces, AgreesWithIdentityOn, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  have c1 : Continuous fun x : AdelicGeneralLinear E N => x.2.val := Units.continuous_val.comp continuous_snd
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun w => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    have c2 : Continuous fun x : AdelicGeneralLinear E N => (x.1.1 w).val :=
      Units.continuous_val.comp ((continuous_apply w).comp (continuous_fst.comp continuous_fst))
    exact isClosed_eq (c2.matrix_elem a b) continuous_const
  · refine isClosed_iInter fun w => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    have c2 : Continuous fun x : AdelicGeneralLinear E N => (x.1.2 w).val :=
      Units.continuous_val.comp ((continuous_apply w).comp (continuous_snd.comp continuous_fst))
    exact isClosed_eq (c2.matrix_elem a b) continuous_const
  · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    exact isClosed_eq (c1.matrix_elem a b) continuous_const
theorem Cd_ne_iff_blkM {R : Type} [Zero R] [One R] (x : Matrix (Fin N) (Fin N) R) : AgreesWithIdentityOn (fun a b => bk I a ≠ bk I b) x ↔ isBlockDiagonalFor I x := by
  constructor
  · intro h a b e
    rw [h a b e, if_neg fun e' => e (by rw [e'])]
  · intro h a b e
    rw [h a b e, if_neg fun e' => e (by rw [e'])]
theorem Cd_le_iff_blkN {R : Type} [Zero R] [One R] (x : Matrix (Fin N) (Fin N) R) : AgreesWithIdentityOn (fun a b => bk I b ≤ bk I a) x ↔ isBlockUnipotentFor I x := by
  constructor
  · intro h
    refine ⟨fun a b e => ?_, fun a b e => h a b e.ge⟩
    rw [h a b e.le, if_neg fun e' => by rw [e'] at e; exact lt_irrefl _ e]
  · intro h a b e
    rcases e.lt_or_eq with e | e
    · rw [h.1 a b e, if_neg fun e' => by rw [e'] at e; exact lt_irrefl _ e]
    · exact h.2 a b e.symm
theorem adelicLevi_isClosed : IsClosed (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)) := by
  have : (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)) = {x | HoldsAtAllPlaces (fun x => AgreesWithIdentityOn (fun a b => bk I a ≠ bk I b) x) x} := by
    ext x
    simp only [SetLike.mem_coe, FundamentalDomainFolding.mem_adelicLevi, Set.mem_ofPred_eq, HoldsAtAllPlaces, Cd_ne_iff_blkM]
  rw [this]
  exact isClosed_holdsAtAllPlaces _
theorem isClosed_adelicUnipotentRadical : IsClosed (AdelicUnipotentRadical₂ E (N := N) I : Set (AdelicGeneralLinear E N)) := by
  have : (AdelicUnipotentRadical₂ E (N := N) I : Set (AdelicGeneralLinear E N)) = {x | HoldsAtAllPlaces (fun x => AgreesWithIdentityOn (fun a b => bk I b ≤ bk I a) x) x} := by
    ext x
    simp only [SetLike.mem_coe, mem_adelicUnipotentRadical_iff, Set.mem_ofPred_eq, HoldsAtAllPlaces, Cd_le_iff_blkN]
  rw [this]
  exact isClosed_holdsAtAllPlaces _
theorem closure_count {G : Type} [Group G] {S : Set G} (hS : S.Countable) : Countable (Subgroup.closure S) := by
  haveI := hS.to_subtype
  rw [FreeGroup.closure_eq_range]
  exact (Set.countable_range (FreeGroup.lift (Subtype.val : S → G))).to_subtype
variable [IsCMField E]
theorem gam_form {x : AdelicGeneralLinear E N} (hx : x ∈ RationalLeviTwoPowerGroup E (N := N) I) :
    ∃ p : ↥(RationalLevi E (N := N) I) × ℤ, x = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 := by
  refine Subgroup.closure_induction (p := fun x _ => ∃ p : ↥(RationalLevi E (N := N) I) × ℤ, x = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2) ?_ ?_ ?_ ?_ hx
  · rintro x (⟨γ, hγ, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨(⟨γ, hγ⟩, 0), by simp [FundamentalDomainFolding.twoPowScalar_zero]⟩
    · exact ⟨(1, k), by simp⟩
  · exact ⟨(1, 0), by simp [FundamentalDomainFolding.twoPowScalar_zero]⟩
  · rintro x y _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨(p.1 * q.1, p.2 + q.2), ?_⟩
    simp only [Subgroup.coe_mul, map_mul, FundamentalDomainFolding.twoPowScalar_add]
    rw [mul_assoc, mul_assoc, ← mul_assoc (sc2 E p.2), FundamentalDomainFolding.twoPowScalar_mul_comm, mul_assoc]
  · rintro x _ ⟨p, rfl⟩
    refine ⟨(p.1⁻¹, -p.2), ?_⟩
    have e : (sc2 E (N := N) p.2)⁻¹ = sc2 E (-p.2) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← FundamentalDomainFolding.twoPowScalar_add, add_neg_cancel, FundamentalDomainFolding.twoPowScalar_zero]
    simp only [_root_.mul_inv_rev, Subgroup.coe_inv, map_inv, e]
    exact (FundamentalDomainFolding.twoPowScalar_mul_comm _ _)
theorem parabolicLattice_le (I I' : Finset ℕ) : RationalParabolicLeviTwoPowerGroup E (N := N) I I' ≤ RationalLeviTwoPowerGroup E I :=
  Subgroup.closure_mono (Set.union_subset_union_left _ (Set.image_mono fun x hx => hx.2))
theorem gam_count {Γ : Subgroup (AdelicGeneralLinear E N)} (hΓ : Γ ≤ RationalLeviTwoPowerGroup E I) (H : Subgroup (AdelicGeneralLinear E N)) : Countable (Γ.subgroupOf H) := by
  haveI : Countable (RationalLeviTwoPowerGroup E (N := N) I) := closure_count (((Set.to_countable _).image _).union (Set.countable_range _))
  exact Function.Injective.countable (f := fun x : Γ.subgroupOf H => (⟨x.1.1, hΓ x.2⟩ : RationalLeviTwoPowerGroup E (N := N) I))
    fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : RationalLeviTwoPowerGroup E (N := N) I => z.1) e))
theorem gam_fin (d1 : DegreeInvariance) (hN : 1 ≤ N) {Γ : Subgroup (AdelicGeneralLinear E N)} (hΓ : Γ ≤ RationalLeviTwoPowerGroup E I) (H : Subgroup (AdelicGeneralLinear E N))
    (Q : Set H) (hQ : IsCompact Q) : (Q ∩ (Γ.subgroupOf H : Set H)).Finite := by
  have hL : IsCompact ((Subtype.val : H → AdelicGeneralLinear E N) '' Q) := hQ.image continuous_subtype_val
  have hf := (FundamentalDomainFolding.fin_pairs (I := I) d1 hN hL).image fun p => AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2
  refine Set.Finite.of_finite_image (f := (Subtype.val : H → AdelicGeneralLinear E N)) (hf.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
  obtain ⟨p, e⟩ := gam_form (hΓ hx2)
  refine ⟨p, ?_, e.symm⟩
  show AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 ∈ (Subtype.val : H → AdelicGeneralLinear E N) '' Q
  rw [← e]
  exact ⟨x, hx1, rfl⟩
end LevelDataPolygons
theorem fdx : LeviHaarAndWeightsExist := by
  intro d1 E _ _ _ N _ _ I I' hN
  haveI : LocallyCompactSpace (AdelicLeviType E N I) := (LevelDataPolygons.adelicLevi_isClosed (I := I)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have cNT : IsClosed ((AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) := by
    rw [Subgroup.coe_inf]
    exact LevelDataPolygons.isClosed_adelicUnipotentRadical.inter LevelDataPolygons.adelicLevi_isClosed
  haveI : LocallyCompactSpace (AdelicRelativeUnipotent E N I I') := cNT.isClosedEmbedding_subtypeVal.locallyCompactSpace
  refine ⟨⟨Measure.haar, inferInstance⟩, ⟨Measure.haar, inferInstance⟩, ?_, ?_⟩
  · obtain ⟨α, hα, _⟩ := existsFundamentalWeight_holds (AdelicLeviType E N I) ((RationalLeviTwoPowerGroup E (N := N) I).subgroupOf (AdelicLevi₂ E I)) (LevelDataPolygons.gam_count le_rfl _)
      fun Q hQ => LevelDataPolygons.gam_fin d1 hN le_rfl _ Q hQ
    exact ⟨α, hα⟩
  · obtain ⟨α, hα, _⟩ := existsFundamentalWeight_holds (AdelicLeviType E N I) ((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E I)) (LevelDataPolygons.gam_count (LevelDataPolygons.parabolicLattice_le I I') _)
      fun Q hQ => LevelDataPolygons.gam_fin d1 hN (LevelDataPolygons.parabolicLattice_le I I') _ Q hQ
    exact ⟨α, hα⟩
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG tG continuous_vG isClosedEmbedding_jG jG_tG_eq_self)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {I I' : Finset ℕ} {i : ℕ}
theorem vG_apply (x : AdelicGeneralLinear E N) (a b : Fin N) : adelicMatrixHom₂ x a b = (((fun w => (x.1.1 w).val a b), (fun w => (x.1.2 w).val a b)), x.2.val a b) := rfl
theorem vG0 {x : AdelicGeneralLinear E N} {a b : Fin N} : adelicMatrixHom₂ x a b = 0 ↔
    (∀ w, (x.1.1 w).val a b = 0) ∧ (∀ w, (x.1.2 w).val a b = 0) ∧ x.2.val a b = 0 := by
  rw [vG_apply]
  simp [Prod.ext_iff, funext_iff, and_assoc]
theorem vG1 {x : AdelicGeneralLinear E N} {a b : Fin N} : adelicMatrixHom₂ x a b = 1 ↔
    (∀ w, (x.1.1 w).val a b = 1) ∧ (∀ w, (x.1.2 w).val a b = 1) ∧ x.2.val a b = 1 := by
  rw [vG_apply]
  simp [Prod.ext_iff, funext_iff, and_assoc]
theorem inM {x : AdelicGeneralLinear E N} : x ∈ AdelicLevi₂ E I ↔ isBlockDiagonalFor I (adelicMatrixHom₂ x) :=
  FundamentalDomainFolding.mem_adelicLevi.trans ⟨fun h a b e => vG0.2 ⟨fun w => h.1 w a b e, fun w => h.2.1 w a b e, h.2.2 a b e⟩,
    fun h => ⟨fun w a b e => (vG0.1 (h a b e)).1 w, fun w a b e => (vG0.1 (h a b e)).2.1 w, fun a b e => (vG0.1 (h a b e)).2.2⟩⟩
theorem inQ {x : AdelicGeneralLinear E N} : x ∈ AdelicParabolic₃ E I ↔ isBlockUpperTriangularFor I (adelicMatrixHom₂ x) :=
  FundamentalDomainFolding.mem_adelicParabolic.trans ⟨fun h a b e => vG0.2 ⟨fun w => h.1 w a b e, fun w => h.2.1 w a b e, h.2.2 a b e⟩,
    fun h => ⟨fun w a b e => (vG0.1 (h a b e)).1 w, fun w a b e => (vG0.1 (h a b e)).2.1 w, fun a b e => (vG0.1 (h a b e)).2.2⟩⟩
theorem entry_eq_one_iff_components {x : AdelicGeneralLinear E N} {a b : Fin N} : adelicMatrixHom₂ x a b = (if a = b then 1 else 0) ↔
    (∀ w, (x.1.1 w).val a b = if a = b then 1 else 0) ∧ (∀ w, (x.1.2 w).val a b = if a = b then 1 else 0) ∧
      x.2.val a b = if a = b then 1 else 0 := by
  split_ifs
  · exact vG1
  · exact vG0
theorem inN {x : AdelicGeneralLinear E N} : x ∈ AdelicUnipotentRadical₂ E I ↔ isBlockUnipotentFor I (adelicMatrixHom₂ x) := by
  refine WeightedUnfolding.mem_adelicUnipotentRadical₂.trans ⟨fun h => ⟨fun a b e => vG0.2 ⟨fun w => (h.1 w).1 a b e, fun w => (h.2.1 w).1 a b e, h.2.2.1 a b e⟩,
    fun a b e => entry_eq_one_iff_components.2 ⟨fun w => (h.1 w).2 a b e, fun w => (h.2.1 w).2 a b e, h.2.2.2 a b e⟩⟩, fun h => ⟨fun w => ⟨fun a b e => (vG0.1 (h.1 a b e)).1 w,
      fun a b e => (entry_eq_one_iff_components.1 (h.2 a b e)).1 w⟩, fun w => ⟨fun a b e => (vG0.1 (h.1 a b e)).2.1 w, fun a b e => (entry_eq_one_iff_components.1 (h.2 a b e)).2.1 w⟩,
      fun a b e => (vG0.1 (h.1 a b e)).2.2, fun a b e => (entry_eq_one_iff_components.1 (h.2 a b e)).2.2⟩⟩
theorem vG_injective₂ : Function.Injective (adelicMatrixHom₂ : AdelicGeneralLinear E N → _) := fun a b h =>
  isClosedEmbedding_jG.injective (Units.ext h)
theorem ent (a b : Fin N) : Continuous fun x : AdelicGeneralLinear E N => adelicMatrixHom₂ x a b := continuous_vG.matrix_elem a b
theorem clM : IsClosed (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)) := by
  have : (AdelicLevi₂ E (N := N) I : Set (AdelicGeneralLinear E N)) = ⋂ a, ⋂ b, ⋂ (_ : bk I a ≠ bk I b), {x | adelicMatrixHom₂ x a b = 0} := by
    ext x
    simp only [SetLike.mem_coe, inM, Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq (ent a b) continuous_const
theorem clQ : IsClosed (AdelicParabolic₃ E (N := N) I : Set (AdelicGeneralLinear E N)) := by
  have : (AdelicParabolic₃ E (N := N) I : Set (AdelicGeneralLinear E N)) = ⋂ a, ⋂ b, ⋂ (_ : bk I b < bk I a), {x | adelicMatrixHom₂ x a b = 0} := by
    ext x
    simp only [SetLike.mem_coe, inQ, Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [this]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq (ent a b) continuous_const
theorem clN : IsClosed (AdelicUnipotentRadical₂ E (N := N) I : Set (AdelicGeneralLinear E N)) := by
  have : (AdelicUnipotentRadical₂ E (N := N) I : Set (AdelicGeneralLinear E N)) = (AdelicParabolic₃ E (N := N) I : Set (AdelicGeneralLinear E N)) ∩
      ⋂ a, ⋂ b, ⋂ (_ : bk I a = bk I b), {x | adelicMatrixHom₂ x a b = if a = b then 1 else 0} := by
    ext x
    simp only [SetLike.mem_coe, inQ, inN, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [this]
  exact clQ.inter (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq (ent a b) continuous_const)
theorem vG_adelicLeviPart {x : AdelicGeneralLinear E N} (h : HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I x) x) : adelicMatrixHom₂ (WeightedUnfolding.adelicLeviPart I x h) = WeightedUnfolding.dgM I (adelicMatrixHom₂ x) := by
  refine Matrix.ext fun a b => ?_
  by_cases e : bk I a = bk I b
  · simp [vG_apply, WeightedUnfolding.adelicLeviPart, WeightedUnfolding.dG, WeightedUnfolding.dgM, e]
  · simp [vG_apply, WeightedUnfolding.adelicLeviPart, WeightedUnfolding.dG, WeightedUnfolding.dgM, e]
    exact ⟨rfl, rfl⟩
section lv
variable [IsCMField E] (st : Step N I I' i)
include st
theorem P_Q {x : AdelicGeneralLinear E N} (h : x ∈ AdelicRelativeParabolic E (N := N) I I') : HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I' x) x := FundamentalDomainFolding.mem_adelicParabolic.1 h.1
def lvP (x : AdelicRelativeParabolic E (N := N) I I') : AdelicGeneralLinear E N := WeightedUnfolding.adelicLeviPart I' x.1 (P_Q st x.2)
theorem adelicMatrix_parabolicLeviPart (x : AdelicRelativeParabolic E (N := N) I I') : adelicMatrixHom₂ (lvP st x) = WeightedUnfolding.dgM I' (adelicMatrixHom₂ x.1) := vG_adelicLeviPart _
theorem parabolicLeviPart_mem (x : AdelicRelativeParabolic E (N := N) I I') : lvP st x ∈ AdelicLevi₂ E (N := N) I' := WeightedUnfolding.adelicLeviPart_mem _
theorem parabolicLeviPart_unipotent (x : AdelicRelativeParabolic E (N := N) I I') : x.1 * (lvP st x)⁻¹ ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I :=
  ⟨WeightedUnfolding.mul_adelicLeviPart_inv_mem _, (AdelicLevi₂ E I).mul_mem x.2.2 ((AdelicLevi₂ E I).inv_mem (WeightedUnfolding.mem_of_mem_adelicLevi_step st (parabolicLeviPart_mem st x)))⟩
theorem lvP_inv (x : AdelicRelativeParabolic E (N := N) I I') : adelicMatrixHom₂ (lvP st x)⁻¹ = WeightedUnfolding.dgM I' (adelicMatrixHom₂ x.1⁻¹) := by
  have hq : isBlockUpperTriangularFor I' (adelicMatrixHom₂ x.1) := inQ.1 x.2.1
  have hq' : isBlockUpperTriangularFor I' (adelicMatrixHom₂ x.1⁻¹) := inQ.1 ((AdelicParabolic₃ E I').inv_mem x.2.1)
  have h1 : adelicMatrixHom₂ (lvP st x) * WeightedUnfolding.dgM I' (adelicMatrixHom₂ x.1⁻¹) = 1 := by
    rw [adelicMatrix_parabolicLeviPart, ← WeightedUnfolding.leviPart_mul₂ hq hq', ← map_mul, mul_inv_cancel, map_one, WeightedUnfolding.leviPart_one₂]
  have h2 : adelicMatrixHom₂ (lvP st x)⁻¹ * adelicMatrixHom₂ (lvP st x) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  calc adelicMatrixHom₂ (lvP st x)⁻¹ = adelicMatrixHom₂ (lvP st x)⁻¹ * (adelicMatrixHom₂ (lvP st x) * WeightedUnfolding.dgM I' (adelicMatrixHom₂ x.1⁻¹)) := by rw [h1, mul_one]
    _ = _ := by rw [← mul_assoc, h2, one_mul]
theorem continuous_leviPart_comp {X : Type} [TopologicalSpace X] {f : X → Matrix (Fin N) (Fin N) (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct E)} (hf : Continuous f) :
    Continuous fun x => WeightedUnfolding.dgM I' (f x) := by
  refine continuous_matrix fun a b => ?_
  by_cases e : bk I' a = bk I' b
  · simpa [WeightedUnfolding.dgM, e] using hf.matrix_elem a b
  · have : (fun x => WeightedUnfolding.dgM I' (f x) a b) = fun _ => 0 := by
      funext x
      simp [WeightedUnfolding.dgM, e]
    rw [this]
    exact continuous_const
theorem continuous_parabolicLeviPart : Continuous (lvP (E := E) st) := by
  refine isClosedEmbedding_jG.isInducing.continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · have : (Units.val ∘ jG ∘ lvP (E := E) st) = fun x => WeightedUnfolding.dgM I' (adelicMatrixHom₂ x.1) := funext fun x => adelicMatrix_parabolicLeviPart st x
    rw [this]
    exact continuous_leviPart_comp st (continuous_vG.comp continuous_subtype_val)
  · have : (fun x => ((jG ∘ lvP (E := E) st) x)⁻¹.val) = fun x : AdelicRelativeParabolic E (N := N) I I' => WeightedUnfolding.dgM I' (adelicMatrixHom₂ x.1⁻¹) :=
      funext fun x => by
        show (jG (lvP st x))⁻¹.val = _
        rw [← map_inv]
        exact lvP_inv st x
    rw [this]
    exact continuous_leviPart_comp st (continuous_vG.comp (continuous_inv.comp continuous_subtype_val))
def eP : ↥(AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) × ↥(AdelicLevi₂ E (N := N) I') ≃ₜ ↥(AdelicRelativeParabolic E (N := N) I I') where
  toFun p := ⟨p.1.1 * p.2.1, (AdelicParabolic₃ E I').mul_mem
      (inQ.2 (inN.1 p.1.2.1).1) (inQ.2 (WeightedUnfolding.blockTriangular_of_blockDiagonal (inM.1 p.2.2))),
    (AdelicLevi₂ E I).mul_mem p.1.2.2 (WeightedUnfolding.mem_of_mem_adelicLevi_step st p.2.2)⟩
  invFun x := (⟨x.1 * (lvP st x)⁻¹, parabolicLeviPart_unipotent st x⟩, ⟨lvP st x, parabolicLeviPart_mem st x⟩)
  left_inv p := by
    have h : lvP st ⟨p.1.1 * p.2.1, (AdelicParabolic₃ E I').mul_mem
      (inQ.2 (inN.1 p.1.2.1).1) (inQ.2 (WeightedUnfolding.blockTriangular_of_blockDiagonal (inM.1 p.2.2))),
      (AdelicLevi₂ E I).mul_mem p.1.2.2 (WeightedUnfolding.mem_of_mem_adelicLevi_step st p.2.2)⟩ = p.2.1 := vG_injective₂ (by
      have hn := inN.1 p.1.2.1
      have hm := inM.1 p.2.2
      rw [adelicMatrix_parabolicLeviPart, map_mul, WeightedUnfolding.leviPart_mul₂ hn.1 (WeightedUnfolding.blockTriangular_of_blockDiagonal hm), (WeightedUnfolding.blockUnipotent_iff_leviPart_eq_one.1 hn).2, one_mul, WeightedUnfolding.leviPart_of_blockDiagonal hm])
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext h)
    simp only [h]
    simp
  right_inv x := Subtype.ext (by simp)
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.mul (continuous_parabolicLeviPart st).inv).subtype_mk _).prodMk ((continuous_parabolicLeviPart st).subtype_mk _)
theorem eP_val_eq (p) : (eP (E := E) st p).1 = p.1.1 * p.2.1 := rfl
end lv
theorem blockDiagonal_of_unitary_of_blockTriangular {𝕜 : Type} [RCLike 𝕜] {g : GL (Fin N) 𝕜} (hk : g ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin N)) (h : isBlockUpperTriangularFor I' g.val) : isBlockDiagonalFor I' g.val := by
  have h1 : g.valᴴ * g.val = 1 := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk
  have h2 : (g⁻¹).val = g.valᴴ := by
    have e : g.val * (g⁻¹).val = 1 := Units.mul_inv g
    calc (g⁻¹).val = (g.valᴴ * g.val) * (g⁻¹).val := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, e, mul_one]
  have h3 := FundamentalDomainFolding.blockTriangular_inv h
  intro a b e
  rcases lt_or_gt_of_ne e with q | q
  · have := h3 b a q
    rw [h2, conjTranspose_apply] at this
    simpa using this
  · exact h a b q
theorem dG_eq_self_of_blkM {R : Type} [CommRing R] {g : GL (Fin N) R} (h : isBlockUpperTriangularFor I' g.val) (h' : isBlockDiagonalFor I' g.val) : WeightedUnfolding.dG I' g h = g :=
  Units.ext (WeightedUnfolding.leviPart_of_blockDiagonal h')
theorem adelicLeviPart_mem_maximalCompact {x : AdelicGeneralLinear E N} (hx : x ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) (h : HoldsAtAllPlaces (fun x => isBlockUpperTriangularFor I' x) x) : WeightedUnfolding.adelicLeviPart I' x h ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N := by
  obtain ⟨k1, k2, k3⟩ := AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 hx
  refine AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun w => ?_, fun w => ?_, AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => ?_⟩
  · show WeightedUnfolding.dG I' (x.1.1 w) (h.1 w) ∈ _
    rw [dG_eq_self_of_blkM (h.1 w) (blockDiagonal_of_unitary_of_blockTriangular (k1 w) (h.1 w))]
    exact k1 w
  · show WeightedUnfolding.dG I' (x.1.2 w) (h.2.1 w) ∈ _
    rw [dG_eq_self_of_blkM (h.2.1 w) (blockDiagonal_of_unitary_of_blockTriangular (k2 w) (h.2.1 w))]
    exact k2 w
  · obtain ⟨i1, i2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 (AutomorphicRepresentationsGL.Loc.mem_Kf.1 k3 v)
    refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩
    · by_cases e : bk I' a = bk I' b
      · simpa [WeightedUnfolding.adelicLeviPart, WeightedUnfolding.dG, WeightedUnfolding.dgM, e, GeneralLinearGroup.map] using i1 a b
      · simp [WeightedUnfolding.adelicLeviPart, WeightedUnfolding.dG, WeightedUnfolding.dgM, e, GeneralLinearGroup.map]
    · by_cases e : bk I' a = bk I' b
      · simpa [WeightedUnfolding.adelicLeviPart, WeightedUnfolding.dG, WeightedUnfolding.dgM, e, GeneralLinearGroup.map] using i2 a b
      · simp [WeightedUnfolding.adelicLeviPart, WeightedUnfolding.dG, WeightedUnfolding.dgM, e, GeneralLinearGroup.map]
variable [IsCMField E]
theorem iwS (st : Step N I I' i) : Ct.IsIwasawaGroupData (AdelicLevi₂ E (N := N) I) (AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (AdelicLevi₂ E (N := N) I') (AdelicRelativeParabolic E (N := N) I I') (LeviMaximalCompact₃ E I) where
  cG := clM
  cN := clN.inter clM
  cL := clM
  cP := clQ.inter clM
  kc := AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄.inter_right clM
  CompactLeGroup := inf_le_right
  PG := inf_le_right
  NP := fun n hn => ⟨inQ.2 (inN.1 hn.1).1, hn.2⟩
  LeviLeParabolic := fun m hm => ⟨inQ.2 (WeightedUnfolding.blockTriangular_of_blockDiagonal (inM.1 hm)), WeightedUnfolding.mem_of_mem_adelicLevi_step st hm⟩
  nor := fun l hl n hn => WeightedUnfolding.conj_mem st hl hn
  eP := ⟨eP st, eP_val_eq st⟩
  keyK := fun x hx => by
    have h := P_Q st hx.2
    refine ⟨_, parabolicLeviPart_unipotent st ⟨x, hx.2⟩, WeightedUnfolding.adelicLeviPart I' x h, ⟨⟨adelicLeviPart_mem_maximalCompact hx.1.1 h, WeightedUnfolding.mem_of_mem_adelicLevi_step st (WeightedUnfolding.adelicLeviPart_mem h)⟩, WeightedUnfolding.adelicLeviPart_mem h⟩, ?_⟩
    simp [lvP]
end Ct
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG tG continuous_vG isClosedEmbedding_jG jG_tG_eq_self AdeleRingProduct φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {I I' : Finset ℕ} {i : ℕ}
theorem mem_relativeUnipotent_iff {x : AdelicGeneralLinear E N} : x ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I ↔ jG x ∈ RelativeConstantTerm.RelativeUnipotentSubgroup (AdeleRingProduct E) I I' := by
  rw [RelativeConstantTerm.mem_relativeUnipotentSubgroup_iff, RelativeConstantTerm.sA_iff]
  exact and_congr inN inM
theorem continuous_toAdelicGeneralLinear : Continuous (tG : GL (Fin N) (AdeleRingProduct E) → AdelicGeneralLinear E N) :=
  isClosedEmbedding_jG.isInducing.continuous_iff.2 (by
    have : (jG ∘ tG : GL (Fin N) (AdeleRingProduct E) → _) = id := funext jG_tG_eq_self
    rw [this]
    exact continuous_id)
def hAf (u : RelativeUnipotentIndex N I I' → AdeleRingProduct E) : AdelicRelativeUnipotent E N I I' := ⟨tG (RelativeConstantTerm.unipotentOfCoordinates I I' u), mem_relativeUnipotent_iff.2 (by rw [jG_tG_eq_self]; exact RelativeConstantTerm.unipotentOfCoordinates_mem u)⟩
def hAi (x : AdelicRelativeUnipotent E N I I') : RelativeUnipotentIndex N I I' → AdeleRingProduct E := RelativeConstantTerm.cV I I' (adelicMatrixHom₂ x.1 - 1)
theorem hAf_c : Continuous (hAf (E := E) (N := N) (I := I) (I' := I')) := by
  have h : Continuous fun u : RelativeUnipotentIndex N I I' → AdeleRingProduct E => (tG (RelativeConstantTerm.unipotentOfCoordinates I I' u) : AdelicGeneralLinear E N) :=
    Continuous.comp (g := (tG : GL (Fin N) (AdeleRingProduct E) → AdelicGeneralLinear E N)) continuous_toAdelicGeneralLinear (RelativeConstantTerm.continuous_unipotentOfCoordinates (R := AdeleRingProduct E))
  exact Continuous.subtype_mk h _
theorem hAi_c : Continuous (hAi (E := E) (N := N) (I := I) (I' := I')) := by
  refine continuous_pi fun p => ?_
  have h : Continuous fun x : AdelicRelativeUnipotent E N I I' => adelicMatrixHom₂ x.1 p.1.1 p.1.2 := (ent p.1.1 p.1.2).comp continuous_subtype_val
  show Continuous fun x : AdelicRelativeUnipotent E N I I' => adelicMatrixHom₂ x.1 p.1.1 p.1.2 - (1 : Matrix (Fin N) (Fin N) (AdeleRingProduct E)) p.1.1 p.1.2
  exact h.sub continuous_const
theorem hAf_hAi (x : AdelicRelativeUnipotent E N I I') : hAf (hAi x) = x := by
  have h : RelativeConstantTerm.unipotentOfCoordinates I I' (RelativeConstantTerm.cV I I' ((jG x.1).val - 1)) = jG x.1 := RelativeConstantTerm.unipotentOfCoordinates_coordinates_sub_one (mem_relativeUnipotent_iff.1 x.2)
  have e : hAi x = RelativeConstantTerm.cV I I' ((jG x.1).val - 1) := rfl
  apply Subtype.ext
  apply isClosedEmbedding_jG.injective
  show jG (tG (RelativeConstantTerm.unipotentOfCoordinates I I' (hAi x))) = jG x.1
  rw [jG_tG_eq_self, e, h]
def hA : (RelativeUnipotentIndex N I I' → AdeleRingProduct E) ≃ₜ AdelicRelativeUnipotent E N I I' where
  toFun := hAf
  invFun := hAi
  left_inv u := by
    show RelativeConstantTerm.cV I I' ((jG (tG (RelativeConstantTerm.unipotentOfCoordinates I I' u))).val - 1) = u
    rw [jG_tG_eq_self, RelativeConstantTerm.cV_unipotentOfCoordinates_sub_one]
  right_inv := hAf_hAi
  continuous_toFun := hAf_c
  continuous_invFun := hAi_c
theorem vG_hA_eq_one_add_sV (u : RelativeUnipotentIndex N I I' → AdeleRingProduct E) : adelicMatrixHom₂ (hA u : AdelicRelativeUnipotent E N I I').1 = 1 + RelativeConstantTerm.sV I I' u := by
  show (jG (tG (RelativeConstantTerm.unipotentOfCoordinates I I' u))).val = _
  rw [jG_tG_eq_self, RelativeConstantTerm.unipotentOfCoordinates_val]
def ht (p : RelativeUnipotentIndex N I I') : ℕ := bk I' p.1.2 - bk I' p.1.1
section ring
variable {R : Type} [CommRing R]
theorem step_ent {y : GL (Fin N) R} (hy : y ∈ RelativeConstantTerm.RelativeUnipotentSubgroup R I I') (v : RelativeUnipotentIndex N I I' → R) (k : ℕ) (hv : ∀ p, v p ≠ 0 → ht p = k + 1)
    (p : RelativeUnipotentIndex N I I') (hp : ht p ≤ k + 1) :
    (RelativeConstantTerm.unipotentOfCoordinates I I' v * y).val p.1.1 p.1.2 = y.val p.1.1 p.1.2 + v p := by
  have hY : RelativeConstantTerm.sA I I' (y.val - 1) := hy
  have e : (RelativeConstantTerm.unipotentOfCoordinates I I' v * y).val = y.val + RelativeConstantTerm.sV I I' v + RelativeConstantTerm.sV I I' v * (y.val - 1) := by
    rw [Units.val_mul, RelativeConstantTerm.unipotentOfCoordinates_val]
    noncomm_ring
  have h1 : (RelativeConstantTerm.sV I I' v) p.1.1 p.1.2 = v p := by
    simp [RelativeConstantTerm.sV, p.2.1, p.2.2]
  have h2 : (RelativeConstantTerm.sV I I' v * (y.val - 1)) p.1.1 p.1.2 = 0 := by
    by_contra q
    obtain ⟨c, c1, c2⟩ := RelativeConstantTerm.ex_mul q
    have d1 := hY _ _ c2
    have d2 : bk I p.1.1 = bk I c ∧ bk I' p.1.1 < bk I' c := by
      by_contra r
      exact c1 (by simp [RelativeConstantTerm.sV, r])
    have d3 : v ⟨(p.1.1, c), d2⟩ ≠ 0 := fun r => c1 (by simp [RelativeConstantTerm.sV, d2, r])
    have d4 := hv _ d3
    have d5 := p.2.2
    simp only [ht] at d4 hp
    omega
  rw [e, Matrix.add_apply, Matrix.add_apply, h1, h2, add_zero]
theorem map_unipotentOfCoordinates {S : Type} [CommRing S] (f : R →+* S) (u : RelativeUnipotentIndex N I I' → R) :
    GeneralLinearGroup.map f (RelativeConstantTerm.unipotentOfCoordinates I I' u) = RelativeConstantTerm.unipotentOfCoordinates I I' (f ∘ u) := by
  apply Units.ext
  show (RelativeConstantTerm.unipotentOfCoordinates I I' u).val.map f = _
  rw [RelativeConstantTerm.unipotentOfCoordinates_val, RelativeConstantTerm.unipotentOfCoordinates_val]
  refine Matrix.ext fun a b => ?_
  by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b
  · by_cases r : a = b
    · subst r
      exact absurd q.2 (lt_irrefl _)
    · simp [RelativeConstantTerm.sV, q, one_apply_ne r]
  · by_cases r : a = b
    · subst r
      simp [RelativeConstantTerm.sV, q]
    · simp [RelativeConstantTerm.sV, q, one_apply_ne r]
end ring
section cov
open RankinSelbergTheory
theorem ht_le (p : RelativeUnipotentIndex N I I') : ht p ≤ I'.card := by
  have := RelativeConstantTerm.blockIndex_le_card (I' := I') p.1.2
  simp only [ht]
  omega
theorem cov_k (y : GL (Fin N) (AdeleRingProduct E)) (hy : y ∈ RelativeConstantTerm.RelativeUnipotentSubgroup (AdeleRingProduct E) I I') (k : ℕ) :
    ∃ η ∈ RelativeConstantTerm.RelativeUnipotentSubgroup E I I', ∀ p : RelativeUnipotentIndex N I I', ht p ≤ k →
      (GeneralLinearGroup.map (φK E) η * y).val p.1.1 p.1.2 ∈ AdeleFundamentalDomain E := by
  induction k with
  | zero =>
    refine ⟨1, one_mem _, fun p hp => ?_⟩
    have := p.2.2
    simp only [ht] at hp
    omega
  | succ k ih =>
    obtain ⟨η, hη, h⟩ := ih
    let y' := GeneralLinearGroup.map (φK E) η * y
    have hy' : y' ∈ RelativeConstantTerm.RelativeUnipotentSubgroup (AdeleRingProduct E) I I' := by
      refine mul_mem ?_ hy
      have : RelativeConstantTerm.sA I I' ((η.val - 1).map (φK E)) := fun a b q => hη a b (fun r => q (by simp [r]))
      show RelativeConstantTerm.sA I I' _
      convert this using 1
      refine Matrix.ext fun a b => ?_
      by_cases r : a = b
      · subst r
        simp [GeneralLinearGroup.map]
      · simp [GeneralLinearGroup.map, one_apply_ne r]
    choose q hq using fun p : RelativeUnipotentIndex N I I' => (existsUnique_add_mem_DA (K := E) (y'.val p.1.1 p.1.2)).exists
    let u : RelativeUnipotentIndex N I I' → E := fun p => if ht p = k + 1 then q p else 0
    refine ⟨RelativeConstantTerm.unipotentOfCoordinates I I' u * η, mul_mem (RelativeConstantTerm.unipotentOfCoordinates_mem u) hη, fun p hp => ?_⟩
    have hv : ∀ p, (φK E ∘ u) p ≠ 0 → ht p = k + 1 := fun p r => by
      by_contra s
      exact r (by simp [u, s])
    have e1 : GeneralLinearGroup.map (φK E) (RelativeConstantTerm.unipotentOfCoordinates I I' u * η) * y = RelativeConstantTerm.unipotentOfCoordinates I I' (φK E ∘ u) * y' := by
      rw [map_mul, map_unipotentOfCoordinates, mul_assoc]
    rw [e1, step_ent hy' _ k hv p hp]
    by_cases s : ht p = k + 1
    · have : (φK E ∘ u) p = φK E (q p) := by simp [u, s]
      rw [this, add_comm]
      exact hq p
    · have : (φK E ∘ u) p = 0 := by simp [u, s]
      rw [this, add_zero]
      exact h p (by omega)
end cov
end Ct
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG tG continuous_vG isClosedEmbedding_jG jG_tG_eq_self AdeleRingProduct φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {I I' : Finset ℕ} {i : ℕ}
variable (E) in
def RationalRelativeUnipotent (I I' : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) := (RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I).map (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _)
theorem mem_rationalRelativeUnipotent_iff {η : GL (Fin N) E} : η ∈ RelativeConstantTerm.RelativeUnipotentSubgroup E I I' ↔ η ∈ RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I := by
  rw [RelativeConstantTerm.mem_relativeUnipotentSubgroup_iff, RelativeConstantTerm.sA_iff]
  exact and_congr WeightedUnfolding.mem_NE.symm FundamentalDomainFolding.mem_rationalLevi.symm
theorem rationalRelativeUnipotent_le_M : RationalRelativeUnipotent E (N := N) I I' ≤ RationalLeviTwoPowerGroup E I := by
  rintro _ ⟨η, hη, rfl⟩
  exact Subgroup.subset_closure (Or.inl ⟨η, hη.2, rfl⟩)
theorem rationalRelativeUnipotent_NT {x : AdelicGeneralLinear E N} (hx : x ∈ RationalRelativeUnipotent E (N := N) I I') : x ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I := by
  obtain ⟨η, hη, rfl⟩ := hx
  refine mem_relativeUnipotent_iff.2 ?_
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
  have h : η ∈ RelativeConstantTerm.RelativeUnipotentSubgroup E I I' := mem_rationalRelativeUnipotent_iff.2 hη
  have h2 : RelativeConstantTerm.unipotentOfCoordinates I I' (RelativeConstantTerm.cV I I' (η.val - 1)) = η := RelativeConstantTerm.unipotentOfCoordinates_coordinates_sub_one h
  rw [← h2, map_unipotentOfCoordinates]
  exact RelativeConstantTerm.unipotentOfCoordinates_mem _
section w
open RankinSelbergTheory
variable [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem cov_N (x : AdelicRelativeUnipotent E N I I') : ∃ γ : (RationalRelativeUnipotent E (N := N) I I').subgroupOf (AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I),
    hAi (γ.1 * x) ∈ AdelicVectorFundamentalDomain E (RelativeUnipotentIndex N I I') := by
  obtain ⟨η, hη, h⟩ := cov_k (E := E) (jG x.1) (mem_relativeUnipotent_iff.1 x.2) I'.card
  have hG : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η ∈ RationalRelativeUnipotent E (N := N) I I' := ⟨η, mem_rationalRelativeUnipotent_iff.1 hη, rfl⟩
  refine ⟨⟨⟨_, rationalRelativeUnipotent_NT hG⟩, hG⟩, fun p _ => ?_⟩
  have hab : p.1.1 ≠ p.1.2 := fun q => by
    have := p.2.2
    rw [q] at this
    exact lt_irrefl _ this
  have e : hAi (⟨_, rationalRelativeUnipotent_NT hG⟩ * x : AdelicRelativeUnipotent E N I I') p = (GeneralLinearGroup.map (φK E) η * jG x.1).val p.1.1 p.1.2 := by
    show (adelicMatrixHom₂ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η * x.1) - 1) p.1.1 p.1.2 = _
    rw [Matrix.sub_apply, one_apply_ne hab, sub_zero, ← LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, ← map_mul]
    rfl
  simpa [e] using h p (ht_le p)
variable [IsCMField E]
theorem exists_weight_relativeUnipotent (hN : 1 ≤ N) (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] :
    ∃ w : AdelicRelativeUnipotent E N I I' → ℝ≥0∞, Measurable w ∧
      (∀ x, ∑' γ : (RationalRelativeUnipotent E (N := N) I I').subgroupOf (AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I), w (γ.1 * x) = 1) ∧
      ∫⁻ x, w x ∂ν ≠ 0 ∧ ∫⁻ x, w x ∂ν ≠ ∞ := by
  haveI : LocallyCompactSpace (AdelicRelativeUnipotent E N I I') := lcS (clN.inter clM)
  haveI : Countable ((RationalRelativeUnipotent E (N := N) I I').subgroupOf (AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I)) := LevelDataPolygons.gam_count rationalRelativeUnipotent_le_M _
  obtain ⟨T, hT, hDT⟩ := exists_isCompact_superset_DV (K := E) (ι := RelativeUnipotentIndex N I I')
  refine exW _ ν (Q := hA '' T) (hT.image hA.continuous) (fun x => ?_) (fun C hC => ?_)
  · obtain ⟨γ, h⟩ := cov_N x
    exact ⟨γ, hAi (γ.1 * x), hDT h, hA.apply_symm_apply _⟩
  · have hf := LevelDataPolygons.gam_fin (I := I) deg1 hN (rationalRelativeUnipotent_le_M (I' := I')) (AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) C hC
    refine (hf.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset fun γ hγ => ?_
    exact ⟨hγ, γ.2⟩
end w
section eq
variable [IsCMField E]
theorem form_of_mem_parabolicLattice {x : AdelicGeneralLinear E N} (hx : x ∈ RationalParabolicLeviTwoPowerGroup E (N := N) I I') :
    ∃ p : ↥(RationalParabolic₃ E (N := N) I' ⊓ RationalLevi E I) × ℤ, x = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 := by
  refine Subgroup.closure_induction (p := fun x _ => ∃ p : ↥(RationalParabolic₃ E (N := N) I' ⊓ RationalLevi E I) × ℤ, x = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2) ?_ ?_ ?_ ?_ hx
  · rintro x (⟨γ, hγ, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨(⟨γ, hγ⟩, 0), by simp [FundamentalDomainFolding.twoPowScalar_zero]⟩
    · exact ⟨(1, k), by simp⟩
  · exact ⟨(1, 0), by simp [FundamentalDomainFolding.twoPowScalar_zero]⟩
  · rintro x y _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨(p.1 * q.1, p.2 + q.2), ?_⟩
    simp only [Subgroup.coe_mul, map_mul, FundamentalDomainFolding.twoPowScalar_add]
    rw [mul_assoc, mul_assoc, ← mul_assoc (sc2 E p.2), FundamentalDomainFolding.twoPowScalar_mul_comm, mul_assoc]
  · rintro x _ ⟨p, rfl⟩
    refine ⟨(p.1⁻¹, -p.2), ?_⟩
    have e : (sc2 E (N := N) p.2)⁻¹ = sc2 E (-p.2) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← FundamentalDomainFolding.twoPowScalar_add, add_neg_cancel, FundamentalDomainFolding.twoPowScalar_zero]
    simp only [_root_.mul_inv_rev, Subgroup.coe_inv, map_inv, e]
    exact (FundamentalDomainFolding.twoPowScalar_mul_comm _ _)
theorem M_le_Q (st : Step N I I' i) : RationalLeviTwoPowerGroup E (N := N) I' ≤ RationalParabolicLeviTwoPowerGroup E I I' := by
  refine (Subgroup.closure_le _).2 ?_
  rintro x (⟨γ, hγ, rfl⟩ | ⟨k, rfl⟩)
  · exact Subgroup.subset_closure (Or.inl ⟨γ, ⟨WeightedUnfolding.mem_QE_of_mem_ME hγ, WeightedUnfolding.mem_ME_of_step st hγ⟩, rfl⟩)
  · exact Subgroup.subset_closure (Or.inr ⟨k, rfl⟩)
theorem N_le_Q : RationalRelativeUnipotent E (N := N) I I' ≤ RationalParabolicLeviTwoPowerGroup E I I' := by
  rintro _ ⟨η, hη, rfl⟩
  exact Subgroup.subset_closure (Or.inl ⟨η, ⟨WeightedUnfolding.mem_rationalParabolic_of_unipotentRadical hη.1, hη.2⟩, rfl⟩)
theorem MN1 {x : AdelicGeneralLinear E N} (hm : x ∈ AdelicLevi₂ E (N := N) I') (hn : x ∈ AdelicUnipotentRadical₂ E (N := N) I') : x = 1 := by
  apply isClosedEmbedding_jG.injective
  rw [map_one]
  exact WeightedUnfolding.eq_one_of_blockDiagonal_of_blockUnipotent (inM.1 hm) (inN.1 hn)
theorem ex_eq (st : Step N I I' i) :
    ∃ eq : ↥((RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E (N := N) I')) × ↥((RationalRelativeUnipotent E (N := N) I I').subgroupOf (AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I)) ≃
      ↥((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E (N := N) I)), ∀ p, ((eq p).1 : AdelicGeneralLinear E N) = p.1.1.1 * p.2.1.1 := by
  let f : ↥((RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E (N := N) I')) × ↥((RationalRelativeUnipotent E (N := N) I I').subgroupOf (AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I)) →
      ↥((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E (N := N) I)) := fun p =>
    ⟨⟨p.1.1.1 * p.2.1.1, (AdelicLevi₂ E I).mul_mem (WeightedUnfolding.mem_of_mem_adelicLevi_step st p.1.1.2) p.2.1.2.2⟩,
      (RationalParabolicLeviTwoPowerGroup E I I').mul_mem (M_le_Q st p.1.2) (N_le_Q p.2.2)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h1 : a.1.1 * b.1.1 = a'.1.1 * b'.1.1 := congrArg (fun z : ↥((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E (N := N) I)) => z.1.1) h
      have h2 : a'.1.1⁻¹ * a.1.1 = b'.1.1 * b.1.1⁻¹ := by
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h1, mul_inv_cancel_right]
      have h3 : a'.1.1⁻¹ * a.1.1 = 1 := MN1 ((AdelicLevi₂ E I').mul_mem ((AdelicLevi₂ E I').inv_mem a'.1.2) a.1.2)
        (h2 ▸ (AdelicUnipotentRadical₂ E I').mul_mem b'.1.2.1 ((AdelicUnipotentRadical₂ E I').inv_mem b.1.2.1))
      have h4 : a.1.1 = a'.1.1 := (inv_mul_eq_one.1 h3).symm
      have h5 : b.1.1 = b'.1.1 := by
        rw [h4] at h1
        exact mul_left_cancel h1
      exact Prod.ext (Subtype.ext (Subtype.ext h4)) (Subtype.ext (Subtype.ext h5))
    · rintro ⟨⟨x, hx⟩, hg⟩
      obtain ⟨⟨⟨δ, hδ⟩, k⟩, rfl⟩ := form_of_mem_parabolicLattice (Subgroup.mem_subgroupOf.1 hg)
      obtain ⟨η, hη, μ, hμ, rfl⟩ := (lev E N I I' i st).2 δ hδ
      have hm : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * sc2 E k ∈ RationalLeviTwoPowerGroup E (N := N) I' := (RationalLeviTwoPowerGroup E I').mul_mem
        (Subgroup.subset_closure (Or.inl ⟨μ, hμ, rfl⟩)) (Subgroup.subset_closure (Or.inr ⟨k, rfl⟩))
      have hmM : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * sc2 E k ∈ AdelicLevi₂ E (N := N) I' := (AdelicLevi₂ E I').mul_mem (FundamentalDomainFolding.rational_mem_adelicLevi hμ) (FundamentalDomainFolding.twoPowScalar_mem k)
      have hG : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η ∈ RationalRelativeUnipotent E (N := N) I I' := ⟨η, hη, rfl⟩
      refine ⟨(⟨⟨_, hmM⟩, hm⟩, ⟨⟨_, rationalRelativeUnipotent_NT hG⟩, hG⟩), Subtype.ext (Subtype.ext ?_)⟩
      show AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ * sc2 E k * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (μ * η) * sc2 E k
      rw [map_mul, mul_assoc, mul_assoc, FundamentalDomainFolding.twoPowScalar_mul_comm]
  exact ⟨Equiv.ofBijective f hf, fun p => rfl⟩
end eq
theorem iwasawaIntegrationFormula_holds : IwasawaIntegrationFormula := by
  intro E _ _ _ N _ _ I I' i st μ μ' ν αQ α' d hμ hμ' hν hd fQ fM
  have hN : 1 ≤ N := by
    have := st.i1
    have := st.i2
    omega
  have S := iwS (E := E) st
  haveI := lcS S.cG
  haveI := lcS S.cL
  haveI : Countable ((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E (N := N) I)) := LevelDataPolygons.gam_count (LevelDataPolygons.parabolicLattice_le I I') _
  haveI : Countable ((RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E (N := N) I')) := LevelDataPolygons.gam_count le_rfl _
  haveI : Countable ((RationalRelativeUnipotent E (N := N) I I').subgroupOf (AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I)) := LevelDataPolygons.gam_count rationalRelativeUnipotent_le_M _
  obtain ⟨w, hw, hwN, hw0, hwf⟩ := exists_weight_relativeUnipotent hN ν
  obtain ⟨eq, heq⟩ := ex_eq (E := E) st
  have hsc := fun (l : ↥(AdelicLevi₂ E (N := N) I')) => lintegral_conj_eq_modulus_mul S ν d l (hd.pos _) (fun F l => hd.sc F l.1 l.2)
  obtain ⟨C, c0, c1, hC⟩ := abstract_iwasawa_formula S μ μ' ν d (hd.meas.comp measurable_subtype_coe) (fun l => hd.pos _)
    (fun l l' => hd.mul _ l.2 _ l'.2) hsc _ _ _ eq heq (fun γ => hd.rat _ γ.2)
    (a := fun m => ENNReal.ofReal (αQ m)) fQ.1.ennreal_ofReal (fun g => FundamentalDomainFolding.tsum_ofReal_eq_one_of_hasSum (fun γ => fQ.2.1 _) (fQ.2.2 g))
    (a' := fun m => ENNReal.ofReal (α' m)) fM.1.ennreal_ofReal (fun g => FundamentalDomainFolding.tsum_ofReal_eq_one_of_hasSum (fun γ => fM.2.1 _) (fM.2.2 g))
    hw hwN hw0 hwf
  refine ⟨C.toReal, ENNReal.toReal_pos c0 c1, fun β hβ hI f hf fN fΓ fK => ?_⟩
  rw [ENNReal.ofReal_toReal c1]
  let bt : AdelicLeviType E N I → ↥(AdelicRelativeParabolic E (N := N) I I') := fun g => ⟨β g, by
    obtain ⟨k, hk, e, hq⟩ := hI g g.2
    exact ⟨hq, e ▸ (AdelicLevi₂ E I).mul_mem g.2 ((AdelicLevi₂ E I).inv_mem hk.2)⟩⟩
  have hb : IsIwasawaPart bt (LeviMaximalCompact₃ E I) := ⟨(hβ.comp measurable_subtype_coe).subtype_mk, fun g => by
    obtain ⟨k, hk, e, -⟩ := hI g g.2
    show (β g)⁻¹ * g ∈ _
    rw [e]
    simpa using hk⟩
  exact hC bt hb f hf fN (fun γ x hx => fΓ _ γ.2 x hx) (fun k hk x hx => fK k ⟨hk.1.1, hk.2⟩ x hx)
end Ct
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG tG continuous_vG isClosedEmbedding_jG jG_tG_eq_self AdeleRingProduct φK ideleToAdele)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
variable {N : ℕ} {I I' : Finset ℕ} {i : ℕ}
section ring
variable {R : Type} [CommRing R]
theorem sum_eq_sum_relativeUnipotentIndex (F : Fin N × Fin N → R) (hF : ∀ x, ¬ (bk I x.1 = bk I x.2 ∧ bk I' x.1 < bk I' x.2) → F x = 0) :
    ∑ x, F x = ∑ p : RelativeUnipotentIndex N I I', F p.1 := by
  calc ∑ x, F x = ∑ x ∈ Finset.univ.filter fun x : Fin N × Fin N => bk I x.1 = bk I x.2 ∧ bk I' x.1 < bk I' x.2, F x :=
        (Finset.sum_filter_of_ne fun x _ h => by_contra fun q => h (hF x q)).symm
    _ = ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).subtype fun x => bk I x.1 = bk I x.2 ∧ bk I' x.1 < bk I' x.2, F p.1 :=
        (Finset.sum_subtype_eq_sum_filter ..).symm
    _ = _ := by rw [Finset.subtype_univ]
theorem mul_mul_apply_eq_sum_prod (h S g : Matrix (Fin N) (Fin N) R) (a b : Fin N) :
    (h * S * g) a b = ∑ x : Fin N × Fin N, h a x.1 * S x.1 x.2 * g x.2 b := by
  rw [Fintype.sum_prod_type_right, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
theorem vecMul_twoSidedMul (h g : Matrix (Fin N) (Fin N) R) (u : RelativeUnipotentIndex N I I' → R) :
    u ᵥ* TM I I' h g = RelativeConstantTerm.cV I I' (h * RelativeConstantTerm.sV I I' u * g) := by
  funext q
  show ∑ p, u p * (h q.1.1 p.1.1 * g p.1.2 q.1.2) = (h * RelativeConstantTerm.sV I I' u * g) q.1.1 q.1.2
  rw [mul_mul_apply_eq_sum_prod, sum_eq_sum_relativeUnipotentIndex (I := I) (I' := I') _ fun x hx => by simp [RelativeConstantTerm.sV, hx]]
  refine Finset.sum_congr rfl fun p _ => ?_
  have : RelativeConstantTerm.sV I I' u p.1.1 p.1.2 = u p := by simp [RelativeConstantTerm.sV, p.2.1, p.2.2]
  rw [this]
  ring
def preservesUnipotentPattern (I I' : Finset ℕ) (h g : Matrix (Fin N) (Fin N) R) : Prop := ∀ X, RelativeConstantTerm.sA I I' X → RelativeConstantTerm.sA I I' (h * X * g)
theorem TM_mul_TM {h g : Matrix (Fin N) (Fin N) R} (s : preservesUnipotentPattern I I' h g) (h' g' : Matrix (Fin N) (Fin N) R) :
    TM I I' h g * TM I I' h' g' = TM I I' (h' * h) (g * g') := by
  apply Matrix.vecMul_injective
  funext u
  show u ᵥ* (_ * _) = u ᵥ* _
  rw [← Matrix.vecMul_vecMul, vecMul_twoSidedMul, vecMul_twoSidedMul, vecMul_twoSidedMul, RelativeConstantTerm.coordMatrix_unipotentCoords (s _ (RelativeConstantTerm.relativeNilpotent_coordinateMatrix u))]
  simp only [mul_assoc]
theorem TM_one_one : TM I I' (1 : Matrix (Fin N) (Fin N) R) 1 = 1 := by
  apply Matrix.vecMul_injective
  funext u
  show u ᵥ* _ = u ᵥ* _
  rw [vecMul_twoSidedMul, Matrix.vecMul_one, one_mul, mul_one, RelativeConstantTerm.unipotentCoords_coordMatrix]
theorem det_unip {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) (b : ι → ℕ) (h1 : ∀ i j, b j < b i → M i j = 0)
    (h2 : ∀ i j, b i = b j → M i j = if i = j then 1 else 0) : M.det = 1 := by
  have ht : M.BlockTriangular b := fun i j e => h1 i j e
  rw [ht.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : M.toSquareBlock b a = 1 := by
    ext i j
    show M i.1 j.1 = _
    rw [h2 _ _ (i.2.trans j.2.symm)]
    simp [Matrix.one_apply, Subtype.ext_iff]
  rw [this, det_one]
theorem det_twoSidedMul_left {h : Matrix (Fin N) (Fin N) R} (hn : isBlockUnipotentFor I' h) : (TM I I' h 1).det = 1 := by
  refine det_unip _ ht (fun p q e => ?_) fun p q e => ?_
  · show h q.1.1 p.1.1 * (1 : Matrix (Fin N) (Fin N) R) p.1.2 q.1.2 = 0
    by_cases r : p.1.2 = q.1.2
    · have := p.2.2
      have := q.2.2
      simp only [ht, r] at e
      rw [hn.1 _ _ (by omega), zero_mul]
    · rw [one_apply_ne r, mul_zero]
  · show h q.1.1 p.1.1 * (1 : Matrix (Fin N) (Fin N) R) p.1.2 q.1.2 = _
    by_cases r : p.1.2 = q.1.2
    · have := p.2.2
      have := q.2.2
      simp only [ht, r] at e
      rw [hn.2 _ _ (by omega), r, one_apply_eq, mul_one]
      by_cases s : q.1.1 = p.1.1
      · have : p = q := Subtype.ext (Prod.ext s.symm r)
        simp [s, this]
      · have : p ≠ q := fun t => s (by rw [t])
        simp [s, this]
    · have : p ≠ q := fun t => r (by rw [t])
      rw [one_apply_ne r, mul_zero, if_neg this]
theorem det_twoSidedMul_right {g : Matrix (Fin N) (Fin N) R} (hn : isBlockUnipotentFor I' g) : (TM I I' 1 g).det = 1 := by
  refine det_unip _ ht (fun p q e => ?_) fun p q e => ?_
  · show (1 : Matrix (Fin N) (Fin N) R) q.1.1 p.1.1 * g p.1.2 q.1.2 = 0
    by_cases r : q.1.1 = p.1.1
    · have := p.2.2
      have := q.2.2
      simp only [ht, r] at e
      rw [hn.1 _ _ (by omega), mul_zero]
    · rw [one_apply_ne r, zero_mul]
  · show (1 : Matrix (Fin N) (Fin N) R) q.1.1 p.1.1 * g p.1.2 q.1.2 = _
    by_cases r : q.1.1 = p.1.1
    · have := p.2.2
      have := q.2.2
      simp only [ht, r] at e
      rw [hn.2 _ _ (by omega), r, one_apply_eq, one_mul]
      by_cases s : p.1.2 = q.1.2
      · have : p = q := Subtype.ext (Prod.ext r.symm s)
        simp [s, this]
      · have : p ≠ q := fun t => s (by rw [t])
        simp [s, this]
    · have : p ≠ q := fun t => r (by rw [t])
      rw [one_apply_ne r, zero_mul, if_neg this]
end ring
section grp
open RankinSelbergTheory
variable {E : Type} [Field E] [NumberField E]
theorem act_mp' {ι : Type} [Fintype ι] [DecidableEq ι] {g : AutomorphicRepresentationsGL.GA E ι} (e : ad g = 1) :
    MeasurePreserving (fun x => act x g) (μV E ι) (μV E ι) := by
  have h := addEquivAddHaarChar_smul_map (μV E ι) (actContinuousAddEquiv g)
  have o : addEquivAddHaarChar (actContinuousAddEquiv g) = 1 := NNReal.coe_injective (by
    show Δ g = 1
    rw [Δ_eq, e])
  rw [o, one_smul] at h
  exact ⟨(act_cont continuous_id continuous_const).measurable, h⟩
def TwoSidedMulUnit (a b : AdelicGeneralLinear E N) (s : preservesUnipotentPattern I I' (adelicMatrixHom₂ a) (adelicMatrixHom₂ b)) (s' : preservesUnipotentPattern I I' (adelicMatrixHom₂ a⁻¹) (adelicMatrixHom₂ b⁻¹)) : AutomorphicRepresentationsGL.GA E (RelativeUnipotentIndex N I I') :=
  tG ⟨TM I I' (adelicMatrixHom₂ a) (adelicMatrixHom₂ b), TM I I' (adelicMatrixHom₂ a⁻¹) (adelicMatrixHom₂ b⁻¹),
    by rw [TM_mul_TM s, ← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one, TM_one_one],
    by rw [TM_mul_TM s', ← map_mul, ← map_mul, mul_inv_cancel, inv_mul_cancel, map_one, TM_one_one]⟩
theorem vG_twoSidedMulUnit (a b : AdelicGeneralLinear E N) (s s') : adelicMatrixHom₂ (TwoSidedMulUnit (I := I) (I' := I') a b s s') = TM I I' (adelicMatrixHom₂ a) (adelicMatrixHom₂ b) := by
  show (jG (tG _)).val = _
  rw [jG_tG_eq_self]
theorem act_twoSidedMulUnit (a b : AdelicGeneralLinear E N) (s s') (u : RelativeUnipotentIndex N I I' → AdeleRingProduct E) :
    act u (TwoSidedMulUnit (I := I) (I' := I') a b s s') = RelativeConstantTerm.cV I I' (adelicMatrixHom₂ a * RelativeConstantTerm.sV I I' u * adelicMatrixHom₂ b) := by
  show u ᵥ* adelicMatrixHom₂ _ = _
  rw [vG_twoSidedMulUnit, vecMul_twoSidedMul]
theorem ad_det {ι : Type} [Fintype ι] [DecidableEq ι] {g : AutomorphicRepresentationsGL.GA E ι} (h : (adelicMatrixHom₂ g).det = 1) : ad g = 1 := by
  have : AutomorphicRepresentationsGL.adelicDet g = 1 := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
    rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, map_one]
    exact h)
  rw [ad, this, AutomorphicRepresentationsGL.ideleNorm_one₂]
theorem hAi_add (A B : Matrix (Fin N) (Fin N) (AdeleRingProduct E)) : RelativeConstantTerm.cV I I' (A + B) = RelativeConstantTerm.cV I I' A + RelativeConstantTerm.cV I I' B := rfl
theorem stb_left_of_mem_NA {n : AdelicGeneralLinear E N} (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) : preservesUnipotentPattern I I' (adelicMatrixHom₂ n) (adelicMatrixHom₂ (1 : AdelicGeneralLinear E N)) := fun X hX => by
  have h1 : RelativeConstantTerm.sA I I' (adelicMatrixHom₂ n - 1) := mem_relativeUnipotent_iff.1 hn
  have e : adelicMatrixHom₂ n * X * adelicMatrixHom₂ (1 : AdelicGeneralLinear E N) = X + (adelicMatrixHom₂ n - 1) * X := by
    rw [map_one]
    noncomm_ring
  rw [e]
  exact RelativeConstantTerm.sA_add hX (RelativeConstantTerm.sA_mul h1 hX)
theorem stb_right_of_mem_NA {n : AdelicGeneralLinear E N} (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) : preservesUnipotentPattern I I' (adelicMatrixHom₂ (1 : AdelicGeneralLinear E N)) (adelicMatrixHom₂ n) := fun X hX => by
  have h1 : RelativeConstantTerm.sA I I' (adelicMatrixHom₂ n - 1) := mem_relativeUnipotent_iff.1 hn
  have e : adelicMatrixHom₂ (1 : AdelicGeneralLinear E N) * X * adelicMatrixHom₂ n = X + X * (adelicMatrixHom₂ n - 1) := by
    rw [map_one]
    noncomm_ring
  rw [e]
  exact RelativeConstantTerm.sA_add hX (RelativeConstantTerm.sA_mul hX h1)
theorem stb_of_mem_MA (hI : I ⊆ I') {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I') : preservesUnipotentPattern I I' (adelicMatrixHom₂ m⁻¹) (adelicMatrixHom₂ m) := fun X hX =>
  RelativeConstantTerm.sA_conj hI (inM.1 ((AdelicLevi₂ E I').inv_mem hm)) (inM.1 hm) hX
end grp
end Ct
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG tG continuous_vG isClosedEmbedding_jG jG_tG_eq_self AdeleRingProduct φK ideleToAdele)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
open RankinSelbergTheory
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {I I' : Finset ℕ} {i : ℕ}
variable [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
def nuA (E : Type) [Field E] [NumberField E] (N : ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (I I' : Finset ℕ) :
    Measure (AdelicRelativeUnipotent E N I I') := (μV E (RelativeUnipotentIndex N I I')).map hA
theorem measurable_hA : Measurable (hA (E := E) (N := N) (I := I) (I' := I')) := hA.continuous.measurable
theorem hAi_m : Measurable (hA (E := E) (N := N) (I := I) (I' := I')).symm := hA.symm.continuous.measurable
theorem hAi_hA (u : RelativeUnipotentIndex N I I' → AdeleRingProduct E) : hAi (hA u : AdelicRelativeUnipotent E N I I') = u := hA.symm_apply_apply u
theorem vG_eq_one_add_sV_hAi (x : AdelicRelativeUnipotent E N I I') : adelicMatrixHom₂ x.1 = 1 + RelativeConstantTerm.sV I I' (hAi x) := by
  have := vG_hA_eq_one_add_sV (hAi x)
  rwa [show hA (hAi x) = x from hA.apply_symm_apply x] at this
theorem coord_l (n : AdelicRelativeUnipotent E N I I') (u : RelativeUnipotentIndex N I I' → AdeleRingProduct E) :
    hAi (n * hA u) = hAi n + RelativeConstantTerm.cV I I' (adelicMatrixHom₂ n.1 * RelativeConstantTerm.sV I I' u * adelicMatrixHom₂ (1 : AdelicGeneralLinear E N)) := by
  show RelativeConstantTerm.cV I I' (adelicMatrixHom₂ (n.1 * (hA u : AdelicRelativeUnipotent E N I I').1) - 1) = _
  rw [map_mul, vG_hA_eq_one_add_sV, map_one, mul_one, mul_add, mul_one, add_sub_right_comm]
  rfl
theorem coord_r (n : AdelicRelativeUnipotent E N I I') (u : RelativeUnipotentIndex N I I' → AdeleRingProduct E) :
    hAi (hA u * n) = hAi n + RelativeConstantTerm.cV I I' (adelicMatrixHom₂ (1 : AdelicGeneralLinear E N) * RelativeConstantTerm.sV I I' u * adelicMatrixHom₂ n.1) := by
  show RelativeConstantTerm.cV I I' (adelicMatrixHom₂ ((hA u : AdelicRelativeUnipotent E N I I').1 * n.1) - 1) = _
  rw [map_mul, vG_hA_eq_one_add_sV, map_one, one_mul, add_mul, one_mul, add_sub_right_comm]
  rfl
theorem aff_mp {g : AutomorphicRepresentationsGL.GA E (RelativeUnipotentIndex N I I')} (e : ad g = 1) (y : RelativeUnipotentIndex N I I' → AdeleRingProduct E) :
    MeasurePreserving (fun u => y + act u g) (μV E (RelativeUnipotentIndex N I I')) (μV E (RelativeUnipotentIndex N I I')) :=
  (measurePreserving_add_left _ y).comp (act_mp' e)
theorem map_unipotentMeasure_of_affine {f : AdelicRelativeUnipotent E N I I' → AdelicRelativeUnipotent E N I I'} (hf : Measurable f) {g : AutomorphicRepresentationsGL.GA E (RelativeUnipotentIndex N I I')} (e : ad g = 1)
    (y : RelativeUnipotentIndex N I I' → AdeleRingProduct E) (h : ∀ u, hAi (f (hA u)) = y + act u g) : (nuA E N I I').map f = nuA E N I I' := by
  have h1 : f ∘ hA = hA ∘ fun u => y + act u g := funext fun u => by
    show f (hA u) = hA (y + act u g)
    rw [← h u]
    exact (hA.apply_symm_apply _).symm
  rw [nuA, Measure.map_map hf measurable_hA, h1, ← Measure.map_map measurable_hA (aff_mp e y).measurable, (aff_mp e y).map_eq]
theorem map_mul_left_unipotentMeasure (n : AdelicRelativeUnipotent E N I I') : (nuA E N I I').map (fun x => n * x) = nuA E N I I' := by
  have hs := stb_left_of_mem_NA (I := I) (I' := I') n.2
  have hs' : preservesUnipotentPattern I I' (adelicMatrixHom₂ n.1⁻¹) (adelicMatrixHom₂ (1 : AdelicGeneralLinear E N)⁻¹) := by
    rw [inv_one]
    exact stb_left_of_mem_NA (I := I) (I' := I') (n⁻¹).2
  refine map_unipotentMeasure_of_affine (measurable_const_mul n) (g := TwoSidedMulUnit n.1 1 hs hs') (ad_det ?_) (hAi n) fun u => ?_
  · rw [vG_twoSidedMulUnit, map_one]
    exact det_twoSidedMul_left (inN.1 n.2.1)
  · rw [coord_l, act_twoSidedMulUnit]
theorem map_mul_right_unipotentMeasure (n : AdelicRelativeUnipotent E N I I') : (nuA E N I I').map (fun x => x * n) = nuA E N I I' := by
  have hs := stb_right_of_mem_NA (I := I) (I' := I') n.2
  have hs' : preservesUnipotentPattern I I' (adelicMatrixHom₂ (1 : AdelicGeneralLinear E N)⁻¹) (adelicMatrixHom₂ n.1⁻¹) := by
    rw [inv_one]
    exact stb_right_of_mem_NA (I := I) (I' := I') (n⁻¹).2
  refine map_unipotentMeasure_of_affine (measurable_mul_const n) (g := TwoSidedMulUnit 1 n.1 hs hs') (ad_det ?_) (hAi n) fun u => ?_
  · rw [vG_twoSidedMulUnit, map_one]
    exact det_twoSidedMul_right (inN.1 n.2.1)
  · rw [coord_r, act_twoSidedMulUnit]
theorem unipotentMeasure_ne_zero : nuA E N I I' ≠ 0 := fun q => by
  have h1 : (nuA E N I I') Set.univ = 0 := by rw [q]; rfl
  rw [nuA, Measure.map_apply measurable_hA MeasurableSet.univ, Set.preimage_univ] at h1
  exact (Measure.IsOpenPosMeasure.open_pos (μ := μV E (RelativeUnipotentIndex N I I')) Set.univ isOpen_univ Set.univ_nonempty) h1
instance nuA_fin : IsFiniteMeasureOnCompacts (nuA E N I I') := ⟨fun A hA' => by
  rw [nuA, Measure.map_apply measurable_hA hA'.isClosed.measurableSet]
  exact (hA.isClosedEmbedding.isCompact_preimage hA').measure_lt_top⟩
instance nuA_left : (nuA E N I I').IsMulLeftInvariant := ⟨map_mul_left_unipotentMeasure⟩
variable [IsCMField E]
theorem nu_eq (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] : ∃ c : NNReal, ν = c • nuA E N I I' := by
  haveI : LocallyCompactSpace (AdelicRelativeUnipotent E N I I') := lcS (clN.inter clM)
  exact uniq ν (nuA E N I I') unipotentMeasure_ne_zero
theorem nu_right (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  obtain ⟨c, hc⟩ := nu_eq ν
  refine ⟨fun g => ?_⟩
  rw [hc]
  ext A hA'
  rw [Measure.map_apply (measurable_mul_const g) hA', Measure.smul_apply, Measure.smul_apply,
    ← Measure.map_apply (measurable_mul_const g) hA', map_mul_right_unipotentMeasure]
theorem int_nu (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] : ∃ c : NNReal, ∀ F : AdelicRelativeUnipotent E N I I' → ℂ,
    ∫ n, F n ∂ν = c • ∫ u, F (hA u) ∂(μV E (RelativeUnipotentIndex N I I')) := by
  obtain ⟨c, hc⟩ := nu_eq ν
  refine ⟨c, fun F => ?_⟩
  rw [hc, integral_smul_nnreal_measure, nuA, hA.measurableEmbedding.integral_map]
theorem conj_co (hI : I ⊆ I') {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I') (s s') (u : RelativeUnipotentIndex N I I' → AdeleRingProduct E) (h : m⁻¹ * (hA u : AdelicRelativeUnipotent E N I I').1 * m ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) :
    (⟨_, h⟩ : AdelicRelativeUnipotent E N I I') = hA (act u (TwoSidedMulUnit (I := I) (I' := I') m⁻¹ m s s')) := by
  apply Subtype.ext
  apply vG_injective₂
  rw [vG_hA_eq_one_add_sV, act_twoSidedMulUnit, RelativeConstantTerm.coordMatrix_unipotentCoords (s _ (RelativeConstantTerm.relativeNilpotent_coordinateMatrix u))]
  show adelicMatrixHom₂ (m⁻¹ * (hA u : AdelicRelativeUnipotent E N I I').1 * m) = _
  rw [map_mul, map_mul, vG_hA_eq_one_add_sV, mul_add, add_mul, mul_one, ← map_mul, inv_mul_cancel, map_one]
theorem sc_ad (hI : I ⊆ I') (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] (F : AdelicGeneralLinear E N → ℂ) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I')
    (hc : ∀ n : AdelicRelativeUnipotent E N I I', m⁻¹ * n.1 * m ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (s s') :
    ∫ n : AdelicRelativeUnipotent E N I I', F (m⁻¹ * n.1 * m) ∂ν = (ad (TwoSidedMulUnit (I := I) (I' := I') m⁻¹ m s s') : ℂ)⁻¹ * ∫ n : AdelicRelativeUnipotent E N I I', F n.1 ∂ν := by
  obtain ⟨c, h⟩ := int_nu ν
  rw [h, h]
  have e1 : ∀ u : RelativeUnipotentIndex N I I' → AdeleRingProduct E, F (m⁻¹ * (hA u : AdelicRelativeUnipotent E N I I').1 * m) =
      (fun v => F (hA v : AdelicRelativeUnipotent E N I I').1) (act u (TwoSidedMulUnit (I := I) (I' := I') m⁻¹ m s s')) := fun u => by
    show _ = F (hA _ : AdelicRelativeUnipotent E N I I').1
    rw [← conj_co hI hm s s' u (hc _)]
  simp_rw [e1]
  have e2 : ∫ u, F (hA (act u (TwoSidedMulUnit (I := I) (I' := I') m⁻¹ m s s')) : AdelicRelativeUnipotent E N I I').1 ∂(μV E (RelativeUnipotentIndex N I I')) =
      (ad (TwoSidedMulUnit (I := I) (I' := I') m⁻¹ m s s') : ℂ)⁻¹ * ∫ u, F (hA u : AdelicRelativeUnipotent E N I I').1 ∂(μV E (RelativeUnipotentIndex N I I')) :=
    int_act (fun v => F (hA v : AdelicRelativeUnipotent E N I I').1) _
  rw [e2, NNReal.smul_def, NNReal.smul_def, Complex.real_smul, Complex.real_smul]
  ring
end Ct
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
open LocalHarmonicAnalysis.FlathNumberField (adelicMatrixHom₂ jG tG continuous_vG isClosedEmbedding_jG jG_tG_eq_self AdeleRingProduct φK ideleToAdele)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace Ct
open RankinSelbergTheory
variable {E : Type} [Field E] [NumberField E] {N : ℕ} {I I' : Finset ℕ} {i : ℕ}
section
variable (df : ModulusEqInvIdeleNormDet) (st : Step N I I' i) (hN : 1 ≤ N)
theorem TM_map_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (h g : Matrix (Fin N) (Fin N) R) :
    TM I I' (h.map f) (g.map f) = (TM I I' h g).map f := by
  ext p q
  simp [TM]
variable [IsCMField E]
include df st hN
theorem modulus_mul₂ {m m' : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I') (hm' : m' ∈ AdelicLevi₂ E (N := N) I') :
    dF I I' (m * m') = dF I I' m * dF I I' m' := by
  have hI := WeightedUnfolding.sub' st
  have hs := WeightedUnfolding.sym' st
  have s1 := stb_of_mem_MA hI hm
  have s1' := stb_of_mem_MA hI ((AdelicLevi₂ E I').inv_mem hm)
  have s2 := stb_of_mem_MA hI hm'
  have s2' := stb_of_mem_MA hI ((AdelicLevi₂ E I').inv_mem hm')
  let g := TwoSidedMulUnit (I := I) (I' := I') m⁻¹ m s1 s1'
  let g' := TwoSidedMulUnit (I := I) (I' := I') m'⁻¹ m' s2 s2'
  have e1 : ideleToAdele (AutomorphicRepresentationsGL.adelicDet g) = (TM I I' (adelicMatrixHom₂ m⁻¹) (adelicMatrixHom₂ m)).det := by
    rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
    show (adelicMatrixHom₂ g).det = _
    rw [vG_twoSidedMulUnit]
  have e2 : ideleToAdele (AutomorphicRepresentationsGL.adelicDet g') = (TM I I' (adelicMatrixHom₂ m'⁻¹) (adelicMatrixHom₂ m')).det := by
    rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
    show (adelicMatrixHom₂ g').det = _
    rw [vG_twoSidedMulUnit]
  have e3 : ideleToAdele (AutomorphicRepresentationsGL.adelicDet g * AutomorphicRepresentationsGL.adelicDet g') = (TM I I' (adelicMatrixHom₂ (m * m')⁻¹) (adelicMatrixHom₂ (m * m'))).det := by
    rw [map_mul, e1, e2, ← det_mul, TM_mul_TM s1, ← map_mul, ← map_mul, _root_.mul_inv_rev]
  rw [df E N I I' hs hI hN _ ((AdelicLevi₂ E I').mul_mem hm hm') _ e3, df E N I I' hs hI hN _ hm _ e1, df E N I I' hs hI hN _ hm' _ e2,
    AutomorphicRepresentationsGL.ideleNorm_mul₃, mul_inv]
theorem modulus_one : dF I I' (1 : AdelicGeneralLinear E N) = 1 := by
  have h := modulus_mul₂ df st hN (one_mem (AdelicLevi₂ E (N := N) I')) (one_mem (AdelicLevi₂ E (N := N) I'))
  rw [mul_one] at h
  have h0 : 0 < dF I I' (1 : AdelicGeneralLinear E N) := Real.exp_pos _
  exact (mul_eq_left₀ h0.ne').1 h.symm
theorem modulus_rational {μ : GL (Fin N) E} (hμ : μ ∈ RationalLevi E (N := N) I') : dF I I' (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ) = 1 := by
  have hI := WeightedUnfolding.sub' st
  have hs := WeightedUnfolding.sym' st
  have hm := FundamentalDomainFolding.rational_mem_adelicLevi hμ
  have hb : isBlockDiagonalFor I' μ.val := FundamentalDomainFolding.mem_rationalLevi.1 hμ
  have hb' : isBlockDiagonalFor I' (μ⁻¹).val := FundamentalDomainFolding.blockDiagonal_inv₂ hb
  have s1 : preservesUnipotentPattern I I' (μ⁻¹).val μ.val := fun X hX => RelativeConstantTerm.sA_conj hI hb' hb hX
  have s2 : preservesUnipotentPattern I I' μ.val (μ⁻¹).val := fun X hX => RelativeConstantTerm.sA_conj hI hb hb' hX
  have e1 : TM I I' (μ⁻¹).val μ.val * TM I I' μ.val (μ⁻¹).val = 1 := by
    rw [TM_mul_TM s1, Units.mul_inv, TM_one_one]
  have e2 : TM I I' μ.val (μ⁻¹).val * TM I I' (μ⁻¹).val μ.val = 1 := by
    rw [TM_mul_TM s2, Units.inv_mul, TM_one_one]
  let c : Eˣ := ⟨(TM I I' (μ⁻¹).val μ.val).det, (TM I I' μ.val (μ⁻¹).val).det, by rw [← det_mul, e1, det_one],
    by rw [← det_mul, e2, det_one]⟩
  have e3 : ideleToAdele (AutomorphicRepresentationsGL.principalIdele₂ E c) = (TM I I' (adelicMatrixHom₂ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ)⁻¹) (adelicMatrixHom₂ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ μ))).det := by
    rw [LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq, ← map_inv, RankinSelbergTheory.adelicMatrix_rationalGL, RankinSelbergTheory.adelicMatrix_rationalGL, TM_map_map]
    exact RingHom.map_det (φK E) _
  rw [df E N I I' hs hI hN _ hm _ e3, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one, inv_one]
theorem modulus_twoPowScalar (k : ℤ) : dF I I' (sc2 E (N := N) k) = 1 := by
  have hI := WeightedUnfolding.sub' st
  have hs := WeightedUnfolding.sym' st
  have e : (TM I I' (adelicMatrixHom₂ (sc2 E (N := N) k)⁻¹) (adelicMatrixHom₂ (sc2 E (N := N) k))) = 1 := by
    apply Matrix.vecMul_injective
    funext u
    show u ᵥ* _ = u ᵥ* _
    rw [vecMul_twoSidedMul, Matrix.vecMul_one]
    have h1 : adelicMatrixHom₂ (sc2 E (N := N) k) * (1 + RelativeConstantTerm.sV I I' u) = (1 + RelativeConstantTerm.sV I I' u) * adelicMatrixHom₂ (sc2 E (N := N) k) := by
      rw [← vG_hA_eq_one_add_sV, ← map_mul, ← map_mul, FundamentalDomainFolding.twoPowScalar_mul_comm]
    have h2 : adelicMatrixHom₂ (sc2 E (N := N) k) * RelativeConstantTerm.sV I I' u = RelativeConstantTerm.sV I I' u * adelicMatrixHom₂ (sc2 E (N := N) k) := by
      rw [mul_add, add_mul, mul_one, one_mul] at h1
      exact add_left_cancel h1
    rw [mul_assoc, ← h2, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, RelativeConstantTerm.unipotentCoords_coordMatrix]
  have := df E N I I' hs hI hN _ (FundamentalDomainFolding.twoPowScalar_mem k) 1 (by rw [e]; simp)
  rw [this, AutomorphicRepresentationsGL.ideleNorm_one₂, inv_one]
theorem modulus_of_mem_leviLattice {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I') : dF I I' γ = 1 := by
  obtain ⟨⟨μ, k⟩, rfl⟩ := LevelDataPolygons.gam_form hγ
  rw [modulus_mul₂ df st hN (FundamentalDomainFolding.rational_mem_adelicLevi μ.2) (FundamentalDomainFolding.twoPowScalar_mem k), modulus_rational df st hN μ.2, modulus_twoPowScalar df st hN, one_mul]
theorem continuous_modulus₂ : Continuous (dF I I' : AdelicGeneralLinear E N → ℝ) := by
  refine Real.continuous_exp.comp (continuous_finsetSum _ fun r _ => ?_)
  have h : ∀ c, Continuous (StandardBlockDegree I' c : AdelicGeneralLinear E N → ℝ) := fun c => FundamentalDomainFolding.deg_cont deg1 _
  have h' : ∀ p, Continuous (BlockLogNormDet I' p : AdelicGeneralLinear E N → ℝ) := fun p => (h _).sub (h _)
  exact (continuous_const.mul (h' _)).sub (continuous_const.mul (h' _))
theorem modulus_pow₂ {k : AdelicGeneralLinear E N} (hk : k ∈ AdelicLevi₂ E (N := N) I') (n : ℕ) : dF I I' (k ^ n) = dF I I' k ^ n := by
  induction n with
  | zero => simpa using modulus_one df st hN
  | succ n ih => rw [pow_succ, modulus_mul₂ df st hN ((AdelicLevi₂ E I').pow_mem hk n) hk, ih, pow_succ]
theorem modulus_of_mem_leviMaximalCompact {k : AdelicGeneralLinear E N} (hk : k ∈ LeviMaximalCompact₃ E (N := N) I') : dF I I' k = 1 := by
  have hc : IsCompact (LeviMaximalCompact₃ E (N := N) I' : Set (AdelicGeneralLinear E N)) := AutomorphicRepresentationsGL.Loc.isCompact_adelicMaximalCompact₄.inter_right clM
  obtain ⟨B, hB⟩ := (hc.image (continuous_modulus₂ df st hN)).bddAbove
  have bd : ∀ x ∈ LeviMaximalCompact₃ E (N := N) I', ¬ 1 < dF I I' x := fun x hx q => by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt q).eventually (eventually_gt_atTop B)).exists
    have h1 : dF I I' (x ^ n) ≤ B := hB ⟨_, (LeviMaximalCompact₃ E I').pow_mem hx n, rfl⟩
    rw [modulus_pow₂ df st hN hx.2] at h1
    exact absurd hn (not_lt.2 h1)
  have h2 : dF I I' k * dF I I' k⁻¹ = 1 := by
    rw [← modulus_mul₂ df st hN hk.2 ((AdelicLevi₂ E I').inv_mem hk.2), mul_inv_cancel, modulus_one df st hN]
  have h3 := bd _ hk
  have h4 := bd _ ((LeviMaximalCompact₃ E I').inv_mem hk)
  have p1 : 0 < dF I I' k := Real.exp_pos _
  have p2 : 0 < dF I I' k⁻¹ := Real.exp_pos _
  nlinarith [not_lt.1 h3, not_lt.1 h4]
theorem isMod [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] :
    IsMod I I' ν (dF I I') where
  pos := fun m => Real.exp_pos _
  meas := (continuous_modulus₂ df st hN).measurable
  mul := fun m hm m' hm' => modulus_mul₂ df st hN hm hm'
  rat := fun γ hγ => modulus_of_mem_leviLattice df st hN hγ
  cpt := fun k hk => modulus_of_mem_leviMaximalCompact df st hN hk
  sc := fun F m hm => by
    have hI := WeightedUnfolding.sub' st
    have hs := WeightedUnfolding.sym' st
    have s1 := stb_of_mem_MA hI hm
    have s1' := stb_of_mem_MA hI ((AdelicLevi₂ E I').inv_mem hm)
    rw [sc_ad hI ν F hm (fun n => WeightedUnfolding.conj_mem st hm n.2) s1 s1']
    have e1 : ideleToAdele (AutomorphicRepresentationsGL.adelicDet (TwoSidedMulUnit (I := I) (I' := I') m⁻¹ m s1 s1')) = (TM I I' (adelicMatrixHom₂ m⁻¹) (adelicMatrixHom₂ m)).det := by
      rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
      show (adelicMatrixHom₂ _).det = _
      rw [vG_twoSidedMulUnit]
    rw [df E N I I' hs hI hN _ hm _ e1, ad]
    simp
end
theorem unipotentUnimodularModulus_of_degree (df : ModulusEqInvIdeleNormDet) (db : ModulusBoundedByPolygon) : UnipotentUnimodularModulus := by
  intro E _ _ _ N _ _ I I' i st ν hν
  have hN : 1 ≤ N := by
    have := st.i1
    have := st.i2
    omega
  refine ⟨nu_right ν, dF I I', isMod df st hN ν, ?_⟩
  obtain ⟨C, hC⟩ := db E N I I' (WeightedUnfolding.sym' st) hN
  exact ⟨C, hC⟩
end Ct
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open RankinSelbergTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂ jG_tG_eq_self)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace AdelicUnipotentCoordinates
open RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ} {E : Type} [Field E] [NumberField E]
theorem vG_Ps_eq_one_add_sV (x : AdelicRowVector E (RelativeUnipotentIndex N I I')) : adelicMatrixHom₂ (AdelicUnipotentPoint I I' x : AdelicGeneralLinear E N) = 1 + sV I I' x :=
  congrArg Units.val (jG_tG_eq_self (unipotentOfCoordinates I I' x))
theorem adelicMatrix_sub_apply (x y : AdelicGeneralLinear E N) (a b : Fin N) : (adelicMatrixHom₂ x - adelicMatrixHom₂ y) a b =
    ((fun w => (x.1.1 w).val a b - (y.1.1 w).val a b, fun w => (x.1.2 w).val a b - (y.1.2 w).val a b), x.2.val a b - y.2.val a b) := rfl
theorem unipotentPattern_adelicMatrix {x : AdelicGeneralLinear E N} (h : x ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) : sA I I' (adelicMatrixHom₂ x - 1) := fun a b hne => by
  obtain ⟨h1, h2, h3⟩ := RelativeConstantTerm.mem_adelicRelativeUnipotent.1 h
  by_contra q
  have z : ∀ {R : Type} [CommRing R] {g : GL (Fin N) R}, g ∈ RelativeUnipotentSubgroup R I I' → g.val a b - (1 : GL (Fin N) R).val a b = 0 :=
    fun {R} _ {g} hg => by_contra fun e => q (hg a b e)
  apply hne
  rw [← map_one (adelicMatrixHom₂ : AdelicGeneralLinear E N →* _), adelicMatrix_sub_apply]
  exact Prod.ext (Prod.ext (funext fun w => z (h1 w)) (funext fun w => z (h2 w))) (z h3)
theorem mem_of_sA {x : AdelicGeneralLinear E N} (h : sA I I' (adelicMatrixHom₂ x - 1)) : x ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I := by
  rw [← map_one (adelicMatrixHom₂ : AdelicGeneralLinear E N →* _)] at h
  refine RelativeConstantTerm.mem_adelicRelativeUnipotent.2 ⟨fun w a b e => h a b fun q => e ?_, fun w a b e => h a b fun q => e ?_, fun a b e => h a b fun q => e ?_⟩
  · rw [adelicMatrix_sub_apply] at q
    exact congrFun (congrArg (fun z => z.1.1) q) w
  · rw [adelicMatrix_sub_apply] at q
    exact congrFun (congrArg (fun z => z.1.2) q) w
  · rw [adelicMatrix_sub_apply] at q
    exact congrArg (fun z => z.2) q
theorem Ps_mem (x : AdelicRowVector E (RelativeUnipotentIndex N I I')) : (AdelicUnipotentPoint I I' x : AdelicGeneralLinear E N) ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I :=
  mem_of_sA (by rw [vG_Ps_eq_one_add_sV, add_sub_cancel_left]; exact relativeNilpotent_coordinateMatrix x)
theorem toAdelicGeneralLinear_continuous : Continuous (tG : GL (Fin N) (AdeleRingProduct E) → AdelicGeneralLinear E N) :=
  ((continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).prodMk (continuous_pi fun w => SymplecticTransfer.glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w))).prodMk
      (SymplecticTransfer.glMap_cont continuous_snd)
def PsH (I I' : Finset ℕ) : AdelicRowVector E (RelativeUnipotentIndex N I I') ≃ₜ AdelicRelativeUnipotent E N I I' where
  toFun x := ⟨AdelicUnipotentPoint I I' x, Ps_mem x⟩
  invFun u := cV I I' (adelicMatrixHom₂ u.1 - 1)
  left_inv x := by
    show cV I I' (adelicMatrixHom₂ (AdelicUnipotentPoint I I' x : AdelicGeneralLinear E N) - 1) = x
    rw [vG_Ps_eq_one_add_sV, add_sub_cancel_left, unipotentCoords_coordMatrix]
  right_inv u := Subtype.ext (RankinSelbergTheory.vG_injective (by
    show adelicMatrixHom₂ (AdelicUnipotentPoint I I' (cV I I' (adelicMatrixHom₂ u.1 - 1)) : AdelicGeneralLinear E N) = _
    rw [vG_Ps_eq_one_add_sV, coordMatrix_unipotentCoords (unipotentPattern_adelicMatrix u.2), add_sub_cancel]))
  continuous_toFun := (toAdelicGeneralLinear_continuous.comp continuous_unipotentOfCoordinates).subtype_mk _
  continuous_invFun := continuous_pi fun p =>
    (((LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_subtype_val).sub continuous_const).matrix_elem p.1.1 p.1.2)
theorem mul_Ps_mul {A B : AdelicGeneralLinear E N} (hA : A ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I) (hB : B ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I)
    (h : A * B ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (x : AdelicRowVector E (RelativeUnipotentIndex N I I')) :
    A * AdelicUnipotentPoint I I' x * B = AdelicUnipotentPoint I I' (cV I I' (adelicMatrixHom₂ (A * B) - 1) + act x (gL I I' A B)) := by
  apply RankinSelbergTheory.vG_injective
  have h1 := unipotentPattern_adelicMatrix h
  have h2 : sA I I' (adelicMatrixHom₂ A * sV I I' x * adelicMatrixHom₂ B) := sA_SQ (relativeParabolicPattern_adelicMatrix hA) (relativeNilpotent_coordinateMatrix x) (relativeParabolicPattern_adelicMatrix hB)
  have e : cV I I' (adelicMatrixHom₂ (A * B) - 1) + cV I I' (adelicMatrixHom₂ A * sV I I' x * adelicMatrixHom₂ B) = cV I I' ((adelicMatrixHom₂ (A * B) - 1) + adelicMatrixHom₂ A * sV I I' x * adelicMatrixHom₂ B) := rfl
  rw [map_mul, map_mul, vG_Ps_eq_one_add_sV, vG_Ps_eq_one_add_sV, gL_act hA hB, e, coordMatrix_unipotentCoords (sA_add h1 h2), map_mul]
  noncomm_ring
theorem det_blk {κ R : Type} [CommRing R] [Fintype κ] [DecidableEq κ] {M : Matrix κ κ R} (f : κ → ℕ) (h1 : ∀ p q, f p < f q → M p q = 0)
    (h2 : ∀ p q, f p = f q → M p q = if p = q then 1 else 0) : M.det = 1 := by
  have hb : BlockTriangular M (OrderDual.toDual ∘ f) := fun p q h => h1 p q h
  rw [BlockTriangular.det hb]
  refine Finset.prod_eq_one fun k _ => ?_
  have : toSquareBlock M (OrderDual.toDual ∘ f) k = 1 := by
    ext ⟨p, hp⟩ ⟨q, hq⟩
    have e : f p = f q := (hp.trans hq.symm)
    simp only [toSquareBlock, toSquareBlockProp, Matrix.one_apply, Subtype.mk.injEq]
    exact h2 p q e
  rw [this, det_one]
variable {R : Type} [CommRing R]
theorem one_of_sA {A : Matrix (Fin N) (Fin N) R} (h : sA I I' (A - 1)) {a b : Fin N} (e : ¬ bk I' a < bk I' b) : A a b = if a = b then 1 else 0 := by
  have : (A - 1) a b = 0 := by_contra fun q => e (h a b q).2
  rw [Matrix.sub_apply, sub_eq_zero, Matrix.one_apply] at this
  exact this
theorem det_leftRightMul_left {A : Matrix (Fin N) (Fin N) R} (h : sA I I' (A - 1)) : (LL I I' A 1).det = 1 := by
  refine det_blk (fun p => bk I' p.1.1) (fun p q e => ?_) fun p q e => ?_
  · simp only [LL, of_apply]
    rw [one_of_sA h (by omega), if_neg, zero_mul]
    intro c
    rw [c] at e
    omega
  · simp only [LL, of_apply]
    rw [one_of_sA h (by omega), Matrix.one_apply]
    by_cases c : p = q
    · simp [c]
    · rw [if_neg c]
      by_cases d : q.1.1 = p.1.1
      · rw [if_neg fun d' => c (Subtype.ext (Prod.ext d.symm d')), mul_zero]
      · rw [if_neg d, zero_mul]
theorem det_leftRightMul_right {B : Matrix (Fin N) (Fin N) R} (h : sA I I' (B - 1)) : (LL I I' 1 B).det = 1 := by
  have l := fun q : RelativeUnipotentIndex N I I' => blockIndex_le_card (I' := I') q.1.2
  refine det_blk (fun p => I'.card - bk I' p.1.2) (fun p q e => ?_) fun p q e => ?_
  · have := l p
    have := l q
    replace e : I'.card - bk I' p.1.2 < I'.card - bk I' q.1.2 := e
    simp only [LL, of_apply]
    rw [one_of_sA h (a := p.1.2) (b := q.1.2) (by omega), if_neg, mul_zero]
    intro c
    rw [c] at e
    omega
  · have := l p
    have := l q
    replace e : I'.card - bk I' p.1.2 = I'.card - bk I' q.1.2 := e
    simp only [LL, of_apply]
    rw [one_of_sA h (a := p.1.2) (b := q.1.2) (by omega), Matrix.one_apply]
    by_cases c : p = q
    · simp [c]
    · rw [if_neg c]
      by_cases d : q.1.1 = p.1.1
      · rw [if_pos d, one_mul, if_neg fun d' => c (Subtype.ext (Prod.ext d.symm d'))]
      · rw [if_neg d, zero_mul]
theorem det_leftRightMul_eq_one {A B : Matrix (Fin N) (Fin N) R} (hA : sA I I' (A - 1)) (hB : sA I I' (B - 1)) (qA : HasRelativeParabolicPattern I I' A) : (LL I I' A B).det = 1 := by
  have : LL I I' A 1 * LL I I' 1 B = LL I I' A B := by
    rw [coordinate_bimultiplication_mul qA SQ_one, one_mul, one_mul]
  rw [← this, det_mul, det_leftRightMul_left hA, det_leftRightMul_right hB, one_mul]
theorem ad_gL {A B : AdelicGeneralLinear E N} (hA : A ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (hB : B ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) : ad (gL I I' A B) = 1 := by
  have h : adelicDet (gL I I' A B) = 1 := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
    rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
    show (adelicMatrixHom₂ (gL I I' A B)).det = _
    rw [parabolic_linearMap_adelicMatrix (mem_P_of_N hA) (mem_P_of_N hB), det_leftRightMul_eq_one (unipotentPattern_adelicMatrix hA) (unipotentPattern_adelicMatrix hB) (relativeParabolicPattern_adelicMatrix (mem_P_of_N hA))]
    simp)
  rw [ad, h, ideleNorm_one₂]
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open RankinSelbergTheory AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂ jG_tG_eq_self)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace AdelicUnipotentCoordinates
open RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ} {i : ℕ} {E : Type} [Field E] [NumberField E]
theorem mp_act {κ : Type} [Fintype κ] [DecidableEq κ] (g : GA E κ) (h : ad g = 1) : MeasurePreserving (fun x => act x g) (μV E κ) (μV E κ) := by
  have h1 : addEquivAddHaarChar (actContinuousAddEquiv g) = 1 := by
    have := RankinSelbergTheory.Δ_eq g
    rw [h] at this
    exact NNReal.coe_injective this
  have h2 := addEquivAddHaarChar_smul_map (μV E κ) (actContinuousAddEquiv g)
  rw [h1, one_smul] at h2
  exact ⟨(actContinuousAddEquiv g).continuous.measurable, h2⟩
instance locallyCompactSpace_unipotent : LocallyCompactSpace (AdelicRelativeUnipotent E N I I') := (PsH (E := E) I I').symm.isClosedEmbedding.locallyCompactSpace
instance secondCountableTopology_unipotent : SecondCountableTopology (AdelicRelativeUnipotent E N I I') := (PsH (E := E) I I').symm.secondCountableTopology
section ms
variable [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem map_haar : ((μV E (RelativeUnipotentIndex N I I')).map (PsH (E := E) I I')).IsHaarMeasure := by
  refine RelativeConstantTerm.haar_of (PsH I I') (μV E (RelativeUnipotentIndex N I I')) fun a => ?_
  have e : (fun u => (PsH (E := E) I I').symm (a * PsH I I' u)) = fun u => cV I I' (adelicMatrixHom₂ a.1 - 1) + act u (gL I I' a.1 1) := by
    funext u
    have := mul_Ps_mul (I := I) (I' := I') (mem_P_of_N a.2) (one_mem _) (by rw [mul_one]; exact a.2) u
    simp only [mul_one] at this
    apply (PsH (E := E) I I').injective
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext this
  rw [e]
  exact (measurePreserving_add_left _ _).comp (mp_act _ (ad_gL a.2 (one_mem _)))
end ms
theorem haar : UnipotentHaarIdentification N I I' i := by
  intro E _ _ _ _ _ st ν hν
  have hh := map_haar (E := E) (N := N) (I := I) (I' := I')
  have e := Measure.isMulLeftInvariant_eq_smul ((μV E (RelativeUnipotentIndex N I I')).map (PsH (E := E) I I')) ν
  obtain ⟨c, hcd⟩ : ∃ c : NNReal, c = Measure.haarScalarFactor ((μV E (RelativeUnipotentIndex N I I')).map (PsH (E := E) I I')) ν := ⟨_, rfl⟩
  rw [← hcd] at e
  have c0 : c ≠ 0 := fun q => by
    have := isOpen_univ.measure_pos ((μV E (RelativeUnipotentIndex N I I')).map (PsH (E := E) I I')) Set.univ_nonempty
    rw [e, q] at this
    simp at this
  refine ⟨c, by exact_mod_cast pos_iff_ne_zero.2 c0, fun f => ?_⟩
  have h1 := (PsH (E := E) (N := N) I I').measurableEmbedding.integral_map (μ := μV E (RelativeUnipotentIndex N I I')) (fun u => f u.1)
  rw [e, integral_smul_nnreal_measure] at h1
  rw [NNReal.smul_def, Complex.real_smul] at h1
  exact h1
theorem rat : RationalUnipotentCoordinates N I I' := by
  intro E _ _
  have mem : ∀ x : GL (Fin N) E, x ∈ RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I ↔ x ∈ RelativeUnipotentSubgroup E I I' := fun x => by
    rw [mem_relativeUnipotentSubgroup_iff, sA_iff, Subgroup.mem_inf, WeightedUnfolding.mem_NE, FundamentalDomainFolding.mem_rationalLevi]
  refine ⟨⟨fun ξ => ⟨unipotentOfCoordinates I I' ξ, (mem _).2 (unipotentOfCoordinates_mem ξ)⟩, fun x => cV I I' (x.1.val - 1), fun ξ => cV_unipotentOfCoordinates_sub_one ξ,
    fun x => Subtype.ext (unipotentOfCoordinates_coordinates_sub_one ((mem _).1 x.2))⟩, fun ξ => ?_⟩
  apply RankinSelbergTheory.vG_injective
  show adelicMatrixHom₂ (rationalToAdelicGL₄ E _ (unipotentOfCoordinates I I' ξ)) = _
  rw [vG_Ps_eq_one_add_sV]
  refine (congrArg Units.val (LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map (unipotentOfCoordinates I I' ξ))).trans ?_
  refine Matrix.ext fun a b => ?_
  show LocalHarmonicAnalysis.FlathNumberField.φK E ((1 + sV I I' ξ) a b) = _
  rw [Matrix.add_apply, Matrix.add_apply, map_add]
  congr 1
  · rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · exact map_one _
    · exact map_zero _
  · by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b
    · simp [sV, q.1, q.2, rv]
    · simp only [sV, of_apply, dif_neg q, map_zero]
theorem ids : KernelArgumentIdentity N I I' i := by
  intro E _ _ _ st n m δ k hn hm hδ
  have hh := WeightedUnfolding.head_mem st hn hδ
  obtain ⟨n₂, e₂⟩ : ∃ n₂, n₂ = (rationalToAdelicGL₄ E _ δ)⁻¹ * (thJ n)⁻¹ * rationalToAdelicGL₄ E _ δ := ⟨_, rfl⟩
  rw [← e₂] at hh
  have hm' := mem_P_of_M (WeightedUnfolding.sub' st) hm
  have hA : m⁻¹ * n₂ ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I := mul_mem (inv_mem hm') (mem_P_of_N hh)
  have hB : n * m ∈ AdelicParabolic₃ E (N := N) I' ⊓ AdelicLevi₂ E I := mul_mem (mem_P_of_N hn) hm'
  have hAB : (m⁻¹ * n₂) * (n * m) ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I := by
    have := WeightedUnfolding.conj_mem st hm (mul_mem hh hn)
    simpa only [mul_assoc] using this
  refine ⟨n₂, cV I I' (adelicMatrixHom₂ ((m⁻¹ * n₂) * (n * m)) - 1), hh, fun x => ?_⟩
  rw [WeightedUnfolding.arg_eq, ← mul_Ps_mul hA hB hAB, ← e₂]
  simp only [mul_assoc]
section md
variable [IsCMField E] [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
theorem ad_mod (st : Step N I I' i) (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] {d : AdelicGeneralLinear E N → ℝ} (hd : C.IsMod I I' ν d) {m : AdelicGeneralLinear E N}
    (hm : m ∈ AdelicLevi₂ E (N := N) I') : (ad (gL I I' m⁻¹ m))⁻¹ = d m := by
  classical
  obtain ⟨c, c0, hc⟩ := haar (N := N) (I := I) (I' := I') (i := i) E st ν inferInstance
  have hm' := mem_P_of_M (WeightedUnfolding.sub' st) hm
  obtain ⟨B, hB, h0⟩ := exists_compact_mem_nhds (0 : AdelicRowVector E (RelativeUnipotentIndex N I I'))
  have pB : 0 < (μV E (RelativeUnipotentIndex N I I')).real B :=
    ENNReal.toReal_pos ((μV E (RelativeUnipotentIndex N I I')).measure_pos_of_mem_nhds h0).ne' hB.measure_lt_top.ne
  let F : AdelicGeneralLinear E N → ℂ := fun u => if u ∈ AdelicUnipotentPoint I I' '' B then 1 else 0
  have inj : Function.Injective (AdelicUnipotentPoint I I' : AdelicRowVector E (RelativeUnipotentIndex N I I') → AdelicGeneralLinear E N) := fun x y e =>
    (PsH (E := E) I I').injective (Subtype.ext e)
  have hF : (fun x => F (AdelicUnipotentPoint I I' x)) = B.indicator 1 := by
    funext x
    simp only [F, inj.mem_set_image, Set.indicator_apply, Pi.one_apply]
  have I0 : ∫ x, F (AdelicUnipotentPoint I I' x) ∂μV E (RelativeUnipotentIndex N I I') = ((μV E (RelativeUnipotentIndex N I I')).real B : ℂ) := by
    rw [hF, integral_indicator hB.measurableSet]
    simp [Measure.real]
  have conj : ∀ x, m⁻¹ * AdelicUnipotentPoint I I' x * m = AdelicUnipotentPoint I I' (act x (gL I I' m⁻¹ m)) := fun x => by
    have := mul_Ps_mul (inv_mem hm') hm' (by rw [inv_mul_cancel]; exact one_mem _) x
    rw [this, inv_mul_cancel, map_one, sub_self]
    have z : cV I I' (0 : Matrix (Fin N) (Fin N) (AdeleRingProduct E)) = 0 := rfl
    rw [z, zero_add]
  have h1 := hc F
  have h2 := hc fun u => F (m⁻¹ * u * m)
  simp only [conj] at h2
  rw [int_act (fun x => F (AdelicUnipotentPoint I I' x)), hd.sc F m hm, ← h1] at h2
  rw [I0] at h1
  have cz : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c0.ne'
  have J : ∫ n : AdelicRelativeUnipotent E N I I', F n.1 ∂ν ≠ 0 := fun q => by
    rw [q, mul_zero] at h1
    exact (Complex.ofReal_ne_zero.2 pB.ne') h1.symm
  have : ((d m : ℝ) : ℂ) = ((ad (gL I I' m⁻¹ m) : ℝ) : ℂ)⁻¹ := by
    apply mul_right_cancel₀ (mul_ne_zero cz J)
    linear_combination h2
  exact_mod_cast this.symm
end md
theorem mod : MOD N I I' i := by
  intro hU E _ _ _ _ _ st
  have hν : (Measure.haar : Measure (AdelicRelativeUnipotent E N I I')).IsHaarMeasure := inferInstance
  obtain ⟨-, d, hd, C, hC⟩ := hU E N I I' i st Measure.haar hν
  refine ⟨C, fun h2 m n₁ n₂ S hS h1 h3 hm hstd hp => ?_⟩
  have hm' := mem_P_of_M (WeightedUnfolding.sub' st) hm
  have f : gL I I' n₂ n₁ * gL I I' m⁻¹ m = gL I I' (m⁻¹ * n₂) (n₁ * m) :=
    gL_mul (mem_P_of_N h3) (mem_P_of_N h1) (inv_mem hm') hm'
  rw [← f, ad_mul, ad_gL h3 h1, one_mul, ad_mod st _ hd hm]
  exact (hC h2 m hm hstd S hS hp).1
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
