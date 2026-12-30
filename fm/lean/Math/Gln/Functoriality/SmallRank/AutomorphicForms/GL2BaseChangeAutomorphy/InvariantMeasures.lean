import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.TateIntegralConvergence
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.CharacterIsolation
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.SchwartzBruhatPureTensors
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier μR μF)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
abbrev G2 (K : Type) [Field K] [NumberField K] := IdeleGroup₃ K × IdeleGroup₃ K
def IdelePairSubgroup (T : Finset (Pl K)) : Subgroup (G2 K) := (Tr T).prod (Tr T)
theorem Tr_closed : IsClosed (Tr T : Set (IdeleGroup₃ K)) := by
  have : (Tr T : Set (IdeleGroup₃ K)) = ⋂ v, ⋂ (_ : v ∉ T), {x | ev v x.2.val = 1} := by
    ext x; simp only [mem_iInter, mem_setOf_eq]; rfl
  rw [this]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq
    ((ev_cont v).comp (Units.continuous_val.comp continuous_snd)) continuous_const
theorem isClosed_Gs : IsClosed (IdelePairSubgroup T : Set (G2 K)) := Tr_closed.prod Tr_closed
instance locallyCompactSpace_ideles_pairs : LocallyCompactSpace (IdelePairSubgroup T) := isClosed_Gs.isClosedEmbedding_subtypeVal.locallyCompactSpace
def ph (g : IdelePairSubgroup T) : ℝ := abI g.1.1 * abI g.1.2
theorem pairModulus_pos (g : IdelePairSubgroup T) : 0 < ph g := mul_pos (ideleNorm_pos₂ _) (ideleNorm_pos₂ _)
theorem continuous_pairModulus : Continuous (ph : IdelePairSubgroup T → ℝ) :=
  (continuous_ideleNorm₃.comp (continuous_fst.comp continuous_subtype_val)).mul (continuous_ideleNorm₃.comp (continuous_snd.comp continuous_subtype_val))
theorem pairModulus_mul (g h : IdelePairSubgroup T) : ph (g * h) = ph g * ph h := by
  show abI (g.1.1 * h.1.1) * abI (g.1.2 * h.1.2) = _
  rw [ideleNorm_mul₃, ideleNorm_mul₃, ph, ph]; ring
def psi' (g : IdelePairSubgroup T) : ℝ≥0∞ := ENNReal.ofReal (ph g)⁻¹
theorem psi_meas : Measurable (psi' : IdelePairSubgroup T → ℝ≥0∞) := ENNReal.measurable_ofReal.comp continuous_pairModulus.measurable.inv
theorem psi_mul (g h : IdelePairSubgroup T) : psi' (g * h) = psi' g * psi' h := by
  rw [psi', psi', psi', pairModulus_mul, mul_inv, ENNReal.ofReal_mul (inv_nonneg.2 (pairModulus_pos g).le)]
theorem psi_ne (g : IdelePairSubgroup T) : psi' g ≠ 0 := by
  simpa [psi'] using pairModulus_pos g
def rr2 (T : Finset (Pl K)) (p : V2 K) : IdelePairSubgroup T := ⟨(sc T (p 0), sc T (p 1)), sc_Tr _, sc_Tr _⟩
theorem measurable_toIdelePairSubgroup : Measurable (rr2 T : V2 K → IdelePairSubgroup T) :=
  ((sc_meas.comp (measurable_pi_apply 0)).prodMk (sc_meas.comp (measurable_pi_apply 1))).subtype_mk
def pz (z : G2 K) : V2 K := ![ideleToAdele z.1, ideleToAdele z.2]
theorem continuous_pz : Continuous (pz : G2 K → V2 K) := pair_cont
def pr2 (T : Finset (Pl K)) (z : G2 K) : IdelePairSubgroup T := rr2 T (pz z)
theorem measurable_idelePairProjection : Measurable (pr2 T : G2 K → IdelePairSubgroup T) := measurable_toIdelePairSubgroup.comp continuous_pz.measurable
theorem idelePairProjection_mul_left (g : IdelePairSubgroup T) (z : G2 K) : pr2 T (g.1 * z) = g * pr2 T z :=
  Subtype.ext (Prod.ext (ideleProjection_mul_left g.2.1 z.1) (ideleProjection_mul_left g.2.2 z.2))
def B2 (T : Finset (Pl K)) : Set (V2 K) := {p | ∀ i, (p i).2 ∈ AfT T}
theorem B2_open : IsOpen (B2 T) := by
  have : B2 T = ⋂ i, (fun p : V2 K => (p i).2) ⁻¹' AfT T := by ext p; simp [B2]
  rw [this]
  exact isOpen_iInter_of_finite fun i => (isOpen_integralOutside₃ T).preimage (continuous_snd.comp (continuous_apply i))
theorem B2_pos : 0 < μV K (Fin 2) (B2 T) := B2_open.measure_pos _ ⟨0, fun i v hv => by simp⟩
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier μR μF)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
theorem lintegral_eq_absDet_mul_lintegral_act (G : GA K (Fin 2)) {h : V2 K → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ p, h p ∂μV K (Fin 2) = ENNReal.ofReal (RankinSelbergTheory.ad G) * ∫⁻ p, h (RankinSelbergTheory.act p G) ∂μV K (Fin 2) := by
  have e := addEquivAddHaarChar_smul_map (μV K (Fin 2)) (RankinSelbergTheory.actContinuousAddEquiv G)
  conv_lhs => rw [← e]
  have hc : Continuous (⇑(RankinSelbergTheory.actContinuousAddEquiv G)) := (RankinSelbergTheory.actContinuousAddEquiv G).continuous
  rw [lintegral_smul_measure, lintegral_map hm hc.measurable, ← RankinSelbergTheory.Δ_eq G]
  simp only [RankinSelbergTheory.Δ, ENNReal.ofReal_coe_nnreal]
  rfl
def rho (T : Finset (Pl K)) : Measure (IdelePairSubgroup T) := (Measure.map (rr2 T) ((μV K (Fin 2)).restrict (B2 T))).withDensity psi'
theorem rho_lint {f : IdelePairSubgroup T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂rho T = ∫⁻ p in B2 T, psi' (rr2 T p) * f (rr2 T p) ∂μV K (Fin 2) := by
  rw [rho, lintegral_withDensity_eq_lintegral_mul _ psi_meas hf, lintegral_map (psi_meas.mul hf) measurable_toIdelePairSubgroup]
  rfl
def uu (g : IdelePairSubgroup T) : Fin 2 → IdeleGroup₃ K := ![g.1.1, g.1.2]
theorem mV_B2 (g : IdelePairSubgroup T) (p : V2 K) : mV (uu g) p ∈ B2 T ↔ p ∈ B2 T := by
  have k : ∀ i v, v ∉ T → ev v (mV (uu g) p i).2 = ev v (p i).2 := fun i v hv => by
    have : ev v (uu g i).2.val = 1 := by
      fin_cases i
      · exact g.2.1 v hv
      · exact g.2.2 v hv
    show ev v ((p i).2 * (uu g i).2.val) = _
    rw [map_mul, this, mul_one]
  constructor
  · intro h i v hv; rw [← k i v hv]; exact h i v hv
  · intro h i v hv; rw [k i v hv]; exact h i v hv
theorem r_mV (g : IdelePairSubgroup T) {p : V2 K} (hp : p ∈ D2 T) : rr2 T (mV (uu g) p) = g * rr2 T p := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · show sc T (p 0 * ideleToAdele g.1.1) = g.1.1 * sc T (p 0)
    rw [mul_comm, sc_mul g.2.1 (hp 0)]
  · show sc T (p 1 * ideleToAdele g.1.2) = g.1.2 * sc T (p 1)
    rw [mul_comm, sc_mul g.2.2 (hp 1)]
instance rho_inv : (rho T).IsMulLeftInvariant := ⟨fun g => Measure.ext_of_lintegral _ fun f hf => by
  have k := rho_lint (hf.comp (measurable_const_mul g))
  simp only [Function.comp] at k
  rw [lintegral_map hf (measurable_const_mul g), k, rho_lint hf]
  have hq : Measurable fun p : V2 K => psi' (rr2 T p) * f (rr2 T p) := (psi_meas.comp measurable_toIdelePairSubgroup).mul (hf.comp measurable_toIdelePairSubgroup)
  have L : ∫⁻ p in B2 T, psi' (rr2 T p) * f (rr2 T p) ∂μV K (Fin 2) = ENNReal.ofReal (RankinSelbergTheory.ad (gd (uu g))) *
      ∫⁻ p, (B2 T).indicator (fun p => psi' (rr2 T p) * f (rr2 T p)) (RankinSelbergTheory.act p (gd (uu g))) ∂μV K (Fin 2) := by
    rw [← lintegral_indicator B2_open.measurableSet, lintegral_eq_absDet_mul_lintegral_act (gd (uu g)) (hq.indicator B2_open.measurableSet)]
  rw [L]
  have e : ∀ᵐ p ∂μV K (Fin 2), (B2 T).indicator (fun p => psi' (rr2 T p) * f (rr2 T p)) (RankinSelbergTheory.act p (gd (uu g))) =
      psi' g * (B2 T).indicator (fun p => psi' (rr2 T p) * f (g * rr2 T p)) p := by
    filter_upwards [D2_ae (T := T)] with p hp
    rw [act_diagonalIdele]
    by_cases c : p ∈ B2 T
    · rw [indicator_of_mem ((mV_B2 g p).2 c), indicator_of_mem c, r_mV g hp, psi_mul]; ring
    · rw [indicator_of_notMem (fun k => c ((mV_B2 g p).1 k)), indicator_of_notMem c, mul_zero]
  have hq2 : Measurable fun p : V2 K => psi' (rr2 T p) * f (g * rr2 T p) :=
    (psi_meas.comp measurable_toIdelePairSubgroup).mul (hf.comp ((measurable_const_mul g).comp measurable_toIdelePairSubgroup))
  rw [lintegral_congr_ae e, lintegral_const_mul _ (hq2.indicator B2_open.measurableSet), lintegral_indicator B2_open.measurableSet,
    ← mul_assoc]
  have one : ENNReal.ofReal (RankinSelbergTheory.ad (gd (uu g))) * psi' g = 1 := by
    rw [psi', absDet_diagonalIdele, ← ENNReal.ofReal_mul (by have := pairModulus_pos g; unfold ph at this; simpa [uu] using this.le)]
    have : abI (uu g 0) * abI (uu g 1) = ph g := rfl
    rw [this, mul_inv_cancel₀ (pairModulus_pos g).ne', ENNReal.ofReal_one]
  rw [one, one_mul]⟩
theorem rho_ne : rho T ≠ 0 := fun e => by
  have h1 := withDensity_eq_zero psi_meas.aemeasurable e
  have h2 : Measure.map (rr2 T) ((μV K (Fin 2)).restrict (B2 T)) = 0 := by
    rw [← ae_eq_bot]
    have : ∀ᵐ g ∂Measure.map (rr2 T) ((μV K (Fin 2)).restrict (B2 T)), False := h1.mono fun g hg => psi_ne g hg
    exact eventually_false_iff_eq_bot.1 this
  rw [Measure.map_eq_zero_iff measurable_toIdelePairSubgroup.aemeasurable, Measure.restrict_eq_zero] at h2
  exact B2_pos.ne' h2
instance rho_fin : IsFiniteMeasureOnCompacts (rho T) := ⟨fun C hC => by
  have hm := hC.measurableSet
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (f := fun g : IdelePairSubgroup T => (ph g)⁻¹)
    (continuous_pairModulus.inv₀ fun g => (pairModulus_pos g).ne').continuousOn
  have hC3 : IsCompact ((fun g : IdelePairSubgroup T => pz g.1) '' C) := hC.image (continuous_pz.comp continuous_subtype_val)
  obtain ⟨N, N0, hN⟩ := RankinSelbergTheory.lev_cpt hC3
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (hC3.image RankinSelbergTheory.inf_cont).isBounded
  have h1 : Measure.map (rr2 T) ((μV K (Fin 2)).restrict (B2 T)) C < ∞ := by
    rw [Measure.map_apply measurable_toIdelePairSubgroup hm, Measure.restrict_apply (measurable_toIdelePairSubgroup hm)]
    refine (measure_mono_ae ?_).trans_lt (RankinSelbergTheory.box_cpt N0 R).measure_lt_top
    filter_upwards [D2_ae (T := T)] with p hp hx
    obtain ⟨hc, hb⟩ : rr2 T p ∈ C ∧ p ∈ B2 T := hx
    have hu : pz (rr2 T p).1 ∈ (fun g : IdelePairSubgroup T => pz g.1) '' C := ⟨_, hc, rfl⟩
    have e : RankinSelbergTheory.inf p = RankinSelbergTheory.inf (pz (rr2 T p).1) := funext fun i => by
      fin_cases i
      · exact (sc_inf (hp 0).1).symm
      · exact (sc_inf (hp 1).1).symm
    refine ⟨by rw [e]; exact hR _ ⟨_, hu, rfl⟩, fun i => mem_integralFiniteAdeles.2 fun v => ?_⟩
    by_cases hv : v ∈ T
    · have h2 := mem_integralFiniteAdeles.1 (hN _ hu i) v
      have h3 : ev v (pz (rr2 T p).1 i).2 = ev v (p i).2 := by
        fin_cases i
        · exact sc_in _ hv ((hp 0).2 v hv)
        · exact sc_in _ hv ((hp 1).2 v hv)
      rw [map_mul, h3] at h2
      rwa [map_mul]
    · rw [map_mul, norm_mul]
      exact mul_le_one₀ (mem_integralFiniteAdeles.1 (natCast_mem (IntegralFiniteAdeles₃ K) N) v) (norm_nonneg _) (hb i v hv)
  rw [rho, withDensity_apply _ hm]
  refine lt_of_le_of_lt (b := ENNReal.ofReal M * Measure.map (rr2 T) ((μV K (Fin 2)).restrict (B2 T)) C) ?_
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)
  rw [← setLIntegral_const]
  refine setLIntegral_mono' hm fun g hg => ENNReal.ofReal_le_ofReal ?_
  exact (le_abs_self _).trans (hM g hg)⟩
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier μR μF)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
abbrev WW (T : Finset (Pl K)) : Set (G2 K) := IdelesUnitOutside T ×ˢ IdelesUnitOutside T
theorem measurableSet_WW : MeasurableSet (WW T : Set (G2 K)) := isClosed_UT.measurableSet.prod isClosed_UT.measurableSet
theorem mem_idelesUnitOutside_of_mem_subgroup {g : IdeleGroup₃ K} (h : g ∈ Tr T) : g ∈ IdelesUnitOutside T := fun v hv => by
  have : ev v g.2.val = 1 := h v hv
  rw [this, norm_one]
instance m2_inv (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] : (m.prod m).IsMulLeftInvariant :=
  ⟨fun g => ((measurePreserving_mul_left m g.1).prod (measurePreserving_mul_left m g.2)).map_eq⟩
def sig (m : Measure (IdeleGroup₃ K)) (T : Finset (Pl K)) : Measure (IdelePairSubgroup T) := Measure.map (pr2 T) ((m.prod m).restrict (WW T))
instance sig_inv (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] : (sig m T).IsMulLeftInvariant := ⟨fun g => by
  have hg : g.1 ∈ WW T := ⟨mem_idelesUnitOutside_of_mem_subgroup g.2.1, mem_idelesUnitOutside_of_mem_subgroup g.2.2⟩
  have hp : (fun z : G2 K => g.1 * z) ⁻¹' WW T = WW T := by
    ext z
    have a := fun (x y : IdeleGroup₃ K) (h : x ∈ IdelesUnitOutside T) => (show y ∈ IdelesUnitOutside T ↔ x * y ∈ IdelesUnitOutside T from
      ⟨fun k => mul_mem_idelesUnitOutside h k, fun k => by simpa using mul_mem_idelesUnitOutside (inv_mem_idelesUnitOutside h) k⟩)
    exact (and_congr (a _ _ hg.1) (a _ _ hg.2)).symm
  have mp := (measurePreserving_mul_left (m.prod m) g.1).restrict_preimage (s := WW T) measurableSet_WW
  rw [hp] at mp
  have e : (fun x : IdelePairSubgroup T => g * x) ∘ pr2 T = pr2 T ∘ fun z : G2 K => g.1 * z := funext fun z => (idelePairProjection_mul_left g z).symm
  rw [sig, Measure.map_map (measurable_const_mul g) measurable_idelePairProjection, e, ← Measure.map_map measurable_idelePairProjection (measurable_const_mul g.1), mp.map_eq]⟩
instance sig_fin (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] : IsFiniteMeasureOnCompacts (sig m T) := ⟨fun C hC => by
  have hm := hC.measurableSet
  rw [sig, Measure.map_apply measurable_idelePairProjection hm, Measure.restrict_apply (measurable_idelePairProjection hm)]
  have hn : IsCompact (({1} : Set ((RP K → ℝˣ) × (CP K → ℂˣ))) ×ˢ (IntegralFiniteAdeleUnits K : Set (FiniteAdeles₄ K)ˣ)) := isCompact_singleton.prod isCompact_UO
  have hC' : IsCompact ((Subtype.val '' C : Set (G2 K)) * (((({1} : Set ((RP K → ℝˣ) × (CP K → ℂˣ))) ×ˢ (IntegralFiniteAdeleUnits K : Set (FiniteAdeles₄ K)ˣ))) ×ˢ
      ((({1} : Set ((RP K → ℝˣ) × (CP K → ℂˣ))) ×ˢ (IntegralFiniteAdeleUnits K : Set (FiniteAdeles₄ K)ˣ))))) :=
    (hC.image continuous_subtype_val).mul (hn.prod hn)
  refine (measure_mono fun z hz => ?_).trans_lt hC'.measure_lt_top
  obtain ⟨h1, h2⟩ := hz
  have key : ∀ x ∈ IdelesUnitOutside T, ((pr T x)⁻¹ * x).1 = 1 ∧ ((pr T x)⁻¹ * x).2 ∈ IntegralFiniteAdeleUnits K := fun x hx => by
    have a : (pr T x).1 = x.1 := by
      have := sc_inf (T := T) (vI_fst_mem_Ua x)
      exact Prod.ext (funext fun w => Units.ext (congrArg (fun z : ArchimedeanCompletionProduct K => z.1 w) this))
        (funext fun w => Units.ext (congrArg (fun z : ArchimedeanCompletionProduct K => z.2 w) this))
    refine ⟨by rw [Prod.fst_mul, Prod.fst_inv, a, inv_mul_cancel], mem_integralFiniteAdeleUnits_iff.2 fun v => ?_⟩
    have e : ‖ev v (pr T x).2.val‖ = ‖ev v x.2.val‖ := by
      by_cases hv : v ∈ T
      · rw [pr, sc_in _ hv (ev_ne x v)]; rfl
      · rw [hx v hv, pr, sc_out _ hv, norm_one]
    have i := nrm_mul_inv (pr T x).2 v
    show ‖ev v (((pr T x).2)⁻¹ * x.2).val‖ = 1
    rw [Units.val_mul, map_mul, norm_mul, ← e, mul_comm]
    exact i
  refine Set.mem_mul.2 ⟨(pr2 T z).1, ⟨_, h1, rfl⟩, ((pr T z.1)⁻¹ * z.1, (pr T z.2)⁻¹ * z.2), ⟨key _ h2.1, key _ h2.2⟩, ?_⟩
  exact Prod.ext (by show pr T z.1 * ((pr T z.1)⁻¹ * z.1) = _; group) (by show pr T z.2 * ((pr T z.2)⁻¹ * z.2) = _; group)⟩
theorem sig_eq (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (T : Finset (Pl K)) : ∃ c : ℝ≥0, sig m T = c • rho T := by
  let h : Measure (IdelePairSubgroup T) := Measure.haar
  have e1 := Measure.isMulLeftInvariant_eq_smul (sig m T) h
  have e2 := Measure.isMulLeftInvariant_eq_smul (rho T) h
  set a := Measure.haarScalarFactor (sig m T) h
  set b := Measure.haarScalarFactor (rho T) h
  have b0 : b ≠ 0 := fun e => rho_ne (T := T) (by rw [e2, e]; simp)
  refine ⟨a / b, ?_⟩
  rw [e1, e2, smul_smul, div_mul_cancel₀ _ b0]
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier μR μF FT)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
theorem pz_mem_B2_of_mem_WW {z : G2 K} (hz : z ∈ WW T) : pz z ∈ B2 T := fun i v hv => by
  fin_cases i
  · exact (hz.1 v hv).le
  · exact (hz.2 v hv).le
theorem pz_rr2_mem_B2 (p : V2 K) : pz (rr2 T p).1 ∈ B2 T := fun i v hv => by
  fin_cases i
  · show ‖ev v (sc T (p 0)).2.val‖ ≤ 1
    rw [sc_out _ hv, norm_one]
  · show ‖ev v (sc T (p 1)).2.val‖ ≤ 1
    rw [sc_out _ hv, norm_one]
theorem inf_pz_rr2 {p : V2 K} (hp : p ∈ D2 T) : inf (pz (rr2 T p).1) = inf p := funext fun i => by
  fin_cases i
  · exact sc_inf (hp 0).1
  · exact sc_inf (hp 1).1
theorem cv_pz_rr2 {p : V2 K} (hp : p ∈ D2 T) {w : Pl K} (hw : w ∈ T) : cv w (pz (rr2 T p).1) = cv w p := funext fun i => by
  fin_cases i
  · exact sc_in _ hw ((hp 0).2 w hw)
  · exact sc_in _ hw ((hp 1).2 w hw)
theorem pz_mem_D2 (z : G2 K) : pz z ∈ D2 T := fun i => by
  fin_cases i
  · exact vI_mem_Dn z.1
  · exact vI_mem_Dn z.2
theorem setIntegral_idele_pairs_eq_mul_integral (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (T : Finset (Pl K)) : ∃ c : ℝ≥0, ∀ F : V2 K → ℂ, Continuous F → (∀ p, F p ≠ 0 → p ∈ B2 T) →
    (∀ p q, p ∈ B2 T → q ∈ B2 T → inf p = inf q → (∀ w ∈ T, cv w p = cv w q) → F p = F q) →
    ∫ z in WW T, F (pz z) * (abI (z.1 * z.2) : ℂ) ∂m.prod m = c * ∫ p, F p ∂μV K (Fin 2) := by
  obtain ⟨c, hc⟩ := sig_eq m T
  refine ⟨c, fun F hF hs hd => ?_⟩
  let f : IdelePairSubgroup T → ℂ := fun g => F (pz g.1) * (ph g : ℂ)
  have fc : Continuous f := (hF.comp (continuous_pz.comp continuous_subtype_val)).mul (Complex.continuous_ofReal.comp continuous_pairModulus)
  have e1 : ∫ z in WW T, F (pz z) * (abI (z.1 * z.2) : ℂ) ∂m.prod m = ∫ g, f g ∂sig m T := by
    rw [sig, integral_map measurable_idelePairProjection.aemeasurable fc.aestronglyMeasurable]
    refine setIntegral_congr_fun measurableSet_WW fun z hz => ?_
    have d := pz_mem_D2 (T := T) z
    have a1 : F (pz z) = F (pz (pr2 T z).1) :=
      hd _ _ (pz_mem_B2_of_mem_WW hz) (pz_rr2_mem_B2 _) (inf_pz_rr2 d).symm fun w hw => (cv_pz_rr2 d hw).symm
    have a2 : ph (pr2 T z) = abI (z.1 * z.2) := by
      show abI (pr T z.1) * abI (pr T z.2) = _
      rw [ideleNorm_ideleProjection hz.1, ideleNorm_ideleProjection hz.2, ideleNorm_mul₃]
    simp only [f, a1, a2]
  have e2 : ∫ g, f g ∂rho T = ∫ p, F p ∂μV K (Fin 2) := by
    have e3 : ∫ p, F p ∂μV K (Fin 2) = ∫ p in B2 T, F p ∂μV K (Fin 2) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
        by_contra c
        exact hp (hs p c)).symm
    rw [rho, integral_withDensity_eq_integral_toReal_smul psi_meas (.of_forall fun g => ENNReal.ofReal_lt_top),
      integral_map measurable_toIdelePairSubgroup.aemeasurable (by
        exact (((psi_meas.ennreal_toReal).aestronglyMeasurable).smul fc.aestronglyMeasurable)), e3]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem B2_open.measurableSet, ae_restrict_of_ae (D2_ae (T := T))] with p hb hp
    have a1 : F (pz (rr2 T p).1) = F p := hd _ _ (pz_rr2_mem_B2 _) hb (inf_pz_rr2 hp) fun w hw => cv_pz_rr2 hp hw
    have a2 : (ph (rr2 T p) : ℂ) ≠ 0 := by exact_mod_cast (pairModulus_pos _).ne'
    simp only [f, a1, psi', ENNReal.toReal_ofReal (inv_nonneg.2 (pairModulus_pos _).le)]
    rw [Complex.real_smul]
    push_cast
    field_simp
  rw [e1, hc, integral_smul_nnreal_measure, e2, NNReal.smul_def, Complex.real_smul]
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier μR μF FT)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
theorem norm_localComponent_le_one_of_notMem {p : V2 K} (h : p ∈ B2 T) {v : Pl K} (hv : v ∉ T) : ‖cv v p‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => h i v hv
theorem FT_eq_of_inf_eq_of_cv_eq {Ψ : V2 K → ℂ} (h : IsSphericalOutside T Ψ) {P Q : V2 K} (hP : P ∈ B2 T) (hQ : Q ∈ B2 T) (e1 : inf P = inf Q)
    (e2 : ∀ w ∈ T, cv w P = cv w Q) : FT Ψ P = FT Ψ Q := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases z : Ψ x = 0
  · simp [z]
  have hx : ∀ i, ∀ v ∉ T, ‖ev v (x i).2‖ ≤ 1 := fun i v hv =>
    (norm_le_pi_norm (cv v x) i).trans (h.2.1 x z v hv)
  have one : χK K (x ⬝ᵥ (P - Q)) = 1 := by
    have h0 : inf x ⬝ᵥ inf (P - Q) = 0 := by
      rw [RankinSelbergTheory.inf_sub, e1, sub_self]; simp
    have h1 : fin x ⬝ᵥ fin (P - Q) ∈ IntegralFiniteAdeles₃ K := sum_mem fun i _ => mem_integralFiniteAdeles.2 fun v => by
      show ‖ev v ((x i).2 * ((P i).2 - (Q i).2))‖ ≤ 1
      rw [map_mul, map_sub, norm_mul]
      by_cases hv : v ∈ T
      · have : ev v (P i).2 = ev v (Q i).2 := congrFun (e2 v hv) i
        simp [this]
      · refine mul_le_one₀ (hx i v hv) (norm_nonneg _) ?_
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP i v hv) ?_)
        rw [norm_neg]; exact hQ i v hv
    rw [RankinSelbergTheory.D.χ_split, h0, RankinSelbergTheory.D.finiteAddChar_eq_one_of_integral h1]
    simp [trI]
  have : x ⬝ᵥ P = x ⬝ᵥ Q + x ⬝ᵥ (P - Q) := by rw [dotProduct_sub]; ring
  beta_reduce
  rw [this, AddChar.map_add_eq_mul, one, mul_one]
theorem idelePairVector_mul (x y : G2 K) : pz (x * y) = mV ![y.1, y.2] (pz x) := funext fun i => by
  fin_cases i <;> simp [pz, mV, map_mul]
def FourierPairIdeleIntegral (m : Measure (IdeleGroup₃ K)) (T : Finset (Pl K)) (Φ Ψ : V2 K → ℂ) (y : G2 K) : ℂ :=
  ∫ x in WW T, Φ (pz x) * FT Ψ (pz (x * y)) * (abI (x.1 * x.2) : ℂ) ∂m.prod m
theorem mV_cont (u : Fin 2 → IdeleGroup₃ K) : Continuous (mV u : V2 K → V2 K) :=
  continuous_pi fun i => (continuous_apply i).mul continuous_const
theorem mV_B2' {u : Fin 2 → IdeleGroup₃ K} (hu : ∀ i, u i ∈ IdelesUnitOutside T) {p : V2 K} (h : p ∈ B2 T) : mV u p ∈ B2 T := fun i v hv => by
  show ‖ev v ((p i).2 * (u i).2.val)‖ ≤ 1
  have hv' : v ∉ T := hv
  rw [map_mul, norm_mul, hu i v hv', mul_one]; exact h i v hv'
theorem J_eq (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] (T : Finset (Pl K)) : ∃ c : ℂ, ∀ Φ Ψ : V2 K → ℂ, IsAdelicSchwartzBruhat Φ → IsAdelicSchwartzBruhat Ψ → IsSphericalOutside T Φ → IsSphericalOutside T Ψ →
    ∀ y ∈ WW T, FourierPairIdeleIntegral m T Φ Ψ y = c * ∫ p, Φ p * FT Ψ (mV ![y.1, y.2] p) ∂μV K (Fin 2) := by
  obtain ⟨c, hc⟩ := setIntegral_idele_pairs_eq_mul_integral m T
  refine ⟨c, fun Φ Ψ hΦ hΨ sΦ sΨ y hy => ?_⟩
  have hu : ∀ i, (![y.1, y.2] : Fin 2 → IdeleGroup₃ K) i ∈ IdelesUnitOutside T := fun i => by
    fin_cases i
    · exact hy.1
    · exact hy.2
  have := hc (fun p => Φ p * FT Ψ (mV ![y.1, y.2] p))
    ((continuous_of_isAdelicSchwartzBruhat hΦ).mul (((Sch.fs hΨ).sb.2.1).comp (mV_cont _))) (fun p hp i v hv => by
      have hne : Φ p ≠ 0 := left_ne_zero_of_mul hp
      exact (norm_le_pi_norm (cv v p) i).trans (sΦ.2.1 p hne v hv))
    fun p q hp hq e1 e2 => by
      have a : Φ p = Φ q := sΦ.2.2 p q e1 e2 fun v hv => ⟨norm_localComponent_le_one_of_notMem hp hv, norm_localComponent_le_one_of_notMem hq hv⟩
      have b : FT Ψ (mV ![y.1, y.2] p) = FT Ψ (mV ![y.1, y.2] q) := FT_eq_of_inf_eq_of_cv_eq sΨ (mV_B2' hu hp) (mV_B2' hu hq)
        (funext fun i => by
          show (p i * ideleToAdele _).1 = (q i * ideleToAdele _).1
          rw [Prod.fst_mul, Prod.fst_mul]
          exact congrArg (· * _) (congrFun e1 i))
        fun w hw => funext fun i => by
          show ev w ((p i).2 * _) = ev w ((q i).2 * _)
          rw [map_mul, map_mul]
          exact congrArg (· * _) (congrFun (e2 w hw) i)
      rw [a, b]
  rw [← this]
  simp only [FourierPairIdeleIntegral, idelePairVector_mul]
theorem dbl {Φ Ψ : V2 K → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) (hΨ : IsAdelicSchwartzBruhat Ψ) (u : Fin 2 → IdeleGroup₃ K) :
    ∫ p, Φ p * FT Ψ (mV u p) ∂μV K (Fin 2) = ∫ p, Ψ p * FT Φ (mV u p) ∂μV K (Fin 2) := by
  have iΦ := (Sch.fs hΦ).sb.1.int
  have iΨ := (Sch.fs hΨ).sb.1.int
  have hd : ∀ p q : V2 K, q ⬝ᵥ mV u p = p ⬝ᵥ mV u q := fun p q => by
    simp only [dotProduct, mV]
    exact Finset.sum_congr rfl fun i _ => by ring
  let H : V2 K × V2 K → ℂ := fun z => Φ z.1 * (Ψ z.2 * χK K (z.2 ⬝ᵥ mV u z.1))
  have Hc : Continuous H := ((continuous_of_isAdelicSchwartzBruhat hΦ).comp continuous_fst).mul (((continuous_of_isAdelicSchwartzBruhat hΨ).comp continuous_snd).mul
    (RankinSelbergTheory.χ_cont continuous_snd ((mV_cont u).comp continuous_fst)))
  have Hi : Integrable H ((μV K (Fin 2)).prod (μV K (Fin 2))) := (iΦ.norm.mul_prod iΨ.norm).mono' Hc.aestronglyMeasurable (.of_forall fun z => by
    simp only [H, norm_mul, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm, mul_one]; exact le_rfl)
  have e1 : ∫ p, Φ p * FT Ψ (mV u p) ∂μV K (Fin 2) = ∫ p, ∫ q, H (p, q) ∂μV K (Fin 2) ∂μV K (Fin 2) :=
    integral_congr_ae (.of_forall fun p => (integral_const_mul _ _).symm)
  have e2 : ∫ p, Ψ p * FT Φ (mV u p) ∂μV K (Fin 2) = ∫ q, ∫ p, H (p, q) ∂μV K (Fin 2) ∂μV K (Fin 2) := by
    refine integral_congr_ae (.of_forall fun q => ?_)
    beta_reduce
    rw [FT, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [H, hd p q]; ring
  rw [e1, e2]
  exact integral_integral_swap (f := fun p q => H (p, q)) Hi
theorem J_symm (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] {Φ Ψ : V2 K → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) (hΨ : IsAdelicSchwartzBruhat Ψ) (sΦ : IsSphericalOutside T Φ) (sΨ : IsSphericalOutside T Ψ)
    {y : G2 K} (hy : y ∈ WW T) : FourierPairIdeleIntegral m T Φ Ψ y = FourierPairIdeleIntegral m T Ψ Φ y := by
  obtain ⟨c, hc⟩ := J_eq m T
  rw [hc Φ Ψ hΦ hΨ sΦ sΨ y hy, hc Ψ Φ hΨ hΦ sΨ sΦ y hy, dbl hΦ hΨ]
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.TateIntegralConvergence
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv Pl toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK finiteAdeleAddChar trI)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector μV inf fin Lev Bd RapidDecayWithFourier μR μF FT)
variable {K : Type} [Field K] [NumberField K] {T : Finset (Pl K)}
def kp (α β : IdeleGroup₃ K →* ℂˣ) (s : ℂ) (y : G2 K) : ℂ := (α⁻¹ y.1 : ℂ) * (β⁻¹ y.2 : ℂ) * (abI (y.1 * y.2) : ℂ) ^ (1 - s)
theorem fz_fz (α β : IdeleGroup₃ K →* ℂˣ) (Φ Ψ : V2 K → ℂ) (s : ℂ) (x y : G2 K) :
    fz α β Φ s x * fz α⁻¹ β⁻¹ (FT Ψ) (1 - s) (x * y) = kp α β s y * (Φ (pz x) * FT Ψ (pz (x * y)) * (abI (x.1 * x.2) : ℂ)) := by
  have t0 : (abI (x.1 * x.2) : ℂ) ≠ 0 := by exact_mod_cast (ideleNorm_pos₂ _).ne'
  have e1 : abI ((x * y).1 * (x * y).2) = abI (x.1 * x.2) * abI (y.1 * y.2) := by
    show abI (x.1 * y.1 * (x.2 * y.2)) = _
    rw [mul_mul_mul_comm, ideleNorm_mul₃]
  have e2 : ((abI (x.1 * x.2) * abI (y.1 * y.2) : ℝ) : ℂ) ^ (1 - s) = (abI (x.1 * x.2) : ℂ) ^ (1 - s) * (abI (y.1 * y.2) : ℂ) ^ (1 - s) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (ideleNorm_pos₂ _).le (ideleNorm_pos₂ _).le]
  have e3 : (abI (x.1 * x.2) : ℂ) ^ s * (abI (x.1 * x.2) : ℂ) ^ (1 - s) = abI (x.1 * x.2) := by
    rw [← Complex.cpow_add _ _ t0]; simp
  have a1 : (α x.1 : ℂ) * (α⁻¹ x.1 : ℂ) = 1 := by simp
  have a2 : (β x.2 : ℂ) * (β⁻¹ x.2 : ℂ) = 1 := by simp
  have a3 : (α⁻¹ (x * y).1 : ℂ) = (α⁻¹ x.1 : ℂ) * (α⁻¹ y.1 : ℂ) := by
    rw [Prod.fst_mul, map_mul, Units.val_mul]
  have a4 : (β⁻¹ (x * y).2 : ℂ) = (β⁻¹ x.2 : ℂ) * (β⁻¹ y.2 : ℂ) := by
    rw [Prod.snd_mul, map_mul, Units.val_mul]
  simp only [fz, kp, e1, e2, a3, a4]
  show Φ (pz x) * _ * (FT Ψ (pz (x * y)) * _) = _
  calc _ = Φ (pz x) * FT Ψ (pz (x * y)) * ((α x.1 : ℂ) * (α⁻¹ x.1 : ℂ)) * ((β x.2 : ℂ) * (β⁻¹ x.2 : ℂ)) * (α⁻¹ y.1 : ℂ) * (β⁻¹ y.2 : ℂ) *
        ((abI (x.1 * x.2) : ℂ) ^ s * (abI (x.1 * x.2) : ℂ) ^ (1 - s)) * (abI (y.1 * y.2) : ℂ) ^ (1 - s) := by ring
    _ = _ := by rw [a1, a2, e3]; ring
theorem mul_mem_tIdelePairs_iff {x y : G2 K} (hx : x ∈ WW T) : x * y ∈ WW T ↔ y ∈ WW T := by
  have a := fun (u v : IdeleGroup₃ K) (h : u ∈ IdelesUnitOutside T) => (show v ∈ IdelesUnitOutside T ↔ u * v ∈ IdelesUnitOutside T from
    ⟨fun k => mul_mem_idelesUnitOutside h k, fun k => by simpa using mul_mem_idelesUnitOutside (inv_mem_idelesUnitOutside h) k⟩)
  exact (and_congr (a _ _ hx.1) (a _ _ hx.2)).symm
theorem P_eq (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] {α β : IdeleGroup₃ K →* ℂˣ} {Φ Ψ : V2 K → ℂ} {s : ℂ}
    (ha : IntegrableOn (fz α β Φ s) (WW T) (m.prod m)) (hb : IntegrableOn (fz α⁻¹ β⁻¹ (FT Ψ) (1 - s)) (WW T) (m.prod m)) :
    (∫ z in WW T, fz α β Φ s z ∂m.prod m) * (∫ z in WW T, fz α⁻¹ β⁻¹ (FT Ψ) (1 - s) z ∂m.prod m) =
      ∫ y in WW T, kp α β s y * FourierPairIdeleIntegral m T Φ Ψ y ∂m.prod m := by
  have sfm : SFinite m := inferInstance
  set M := m.prod m with hM
  have sfM : SFinite M := Measure.prod.instSFinite
  have liM : M.IsMulLeftInvariant := m2_inv m
  let a := (WW T).indicator (fz α β Φ s)
  let b := (WW T).indicator (fz α⁻¹ β⁻¹ (FT Ψ) (1 - s))
  have ia : Integrable a M := (integrable_indicator_iff measurableSet_WW).2 ha
  have ib : Integrable b M := (integrable_indicator_iff measurableSet_WW).2 hb
  have mp := measurePreserving_prod_mul M M
  have me : MeasurableEmbedding fun z : G2 K × G2 K => (z.1, z.1 * z.2) := (MeasurableEquiv.shearMulRight (G2 K)).measurableEmbedding
  have I0 := ia.mul_prod ib
  have I1 : Integrable (fun z : G2 K × G2 K => a z.1 * b (z.1 * z.2)) (M.prod M) := (mp.integrable_comp_emb me).2 I0
  have e0 : (∫ z in WW T, fz α β Φ s z ∂M) * (∫ z in WW T, fz α⁻¹ β⁻¹ (FT Ψ) (1 - s) z ∂M) =
      ∫ z : G2 K × G2 K, a z.1 * b (z.1 * z.2) ∂M.prod M := by
    have t := mp.integral_comp me (fun z => a z.1 * b z.2)
    have q := integral_prod_mul (μ := M) (ν := M) a b
    rw [← integral_indicator measurableSet_WW, ← integral_indicator measurableSet_WW]
    exact q.symm.trans t.symm
  rw [e0, integral_prod_symm _ I1, ← integral_indicator measurableSet_WW]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : y ∈ WW T
  · rw [indicator_of_mem hy, FourierPairIdeleIntegral, ← integral_const_mul, ← integral_indicator measurableSet_WW]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ WW T
    · simp only [a, b, Function.comp]
      rw [indicator_of_mem hx, indicator_of_mem ((mul_mem_tIdelePairs_iff hx).2 hy), indicator_of_mem hx, fz_fz]
    · simp only [a, b, Function.comp]
      rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  · rw [indicator_of_notMem hy]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ WW T
    · simp only [a, b, Function.comp]
      rw [indicator_of_notMem (fun k => hy ((mul_mem_tIdelePairs_iff hx).1 k)), mul_zero]; rfl
    · simp only [a, b, Function.comp]
      rw [indicator_of_notMem hx, zero_mul]; rfl
theorem doubleTateIntegral_eq_setIntegral_tIdelePairs (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β)
    (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) {Φ : V2 K → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fz α β Φ s) (WW T) (m.prod m) ∧ DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s = ∫ z in WW T, fz α β Φ s z ∂m.prod m := by
  have h := fz_int m T hα hβ ua ub hΦ hs
  refine ⟨?_, ?_⟩
  · rw [Measure.prod_restrict] at h; exact h
  · rw [doubleTateIntegral_eq_integral_prod m h, Measure.prod_restrict]
theorem doubleTateIntegral_swapFourier_eq_setIntegral (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β)
    (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) {Ψ : V2 K → ℂ} (hs' : IsAdelicSchwartzBruhat (swappedFourierTransform Ψ)) {s : ℂ} (hs : 0 < s.re) :
    DoubleTateIntegral (IdelesUnitOutside T) m β⁻¹ α⁻¹ (swappedFourierTransform Ψ) s = ∫ z in WW T, fz α⁻¹ β⁻¹ (FT Ψ) s z ∂m.prod m := by
  have h := fz_int m T hβ.inv hα.inv (α := β⁻¹) (β := α⁻¹) (by simpa using ub) (by simpa using ua) hs' hs
  rw [doubleTateIntegral_eq_integral_prod m h, ← Measure.prod_restrict, ← integral_prod_swap]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : swappedFourierTransform Ψ ![ideleToAdele z.2, ideleToAdele z.1] = FT Ψ ![ideleToAdele z.1, ideleToAdele z.2] := by
    rw [swapFourier_apply]; congr 1; funext i; fin_cases i <;> simp [sp]
  simp only [fz, Prod.fst_swap, Prod.snd_swap, e, mul_comm z.2 z.1]
  ring
theorem exch (sb : SchwartzTwoVariableClosure) (m : Measure (IdeleGroup₃ K)) [m.IsHaarMeasure] {α β : IdeleGroup₃ K →* ℂˣ} (hα : Continuous α) (hβ : Continuous β)
    (ua : ∀ a, ‖(α a : ℂ)‖ = 1) (ub : ∀ a, ‖(β a : ℂ)‖ = 1) {Φ Ψ : V2 K → ℂ} (hΦ : IsAdelicSchwartzBruhat Φ) (hΨ : IsAdelicSchwartzBruhat Ψ) (sΦ : IsSphericalOutside T Φ) (sΨ : IsSphericalOutside T Ψ)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    DoubleTateIntegral (IdelesUnitOutside T) m α β Φ s * DoubleTateIntegral (IdelesUnitOutside T) m β⁻¹ α⁻¹ (swappedFourierTransform Ψ) (1 - s) = DoubleTateIntegral (IdelesUnitOutside T) m β⁻¹ α⁻¹ (swappedFourierTransform Φ) (1 - s) * DoubleTateIntegral (IdelesUnitOutside T) m α β Ψ s := by
  have s1 : 0 < (1 - s).re := by simp; linarith
  have ua' : ∀ a, ‖(α⁻¹ a : ℂ)‖ = 1 := by simpa using ua
  have ub' : ∀ a, ‖(β⁻¹ a : ℂ)‖ = 1 := by simpa using ub
  have hF : ∀ {Θ : V2 K → ℂ}, IsAdelicSchwartzBruhat Θ → IsAdelicSchwartzBruhat (FT Θ) := fun h => (Sch.fs h).ft.isSchwartzBruhat₃
  obtain ⟨iΦ, eΦ⟩ := doubleTateIntegral_eq_setIntegral_tIdelePairs (T := T) m hα hβ ua ub hΦ h0
  obtain ⟨iΨ, eΨ⟩ := doubleTateIntegral_eq_setIntegral_tIdelePairs (T := T) m hα hβ ua ub hΨ h0
  obtain ⟨jΦ, -⟩ := doubleTateIntegral_eq_setIntegral_tIdelePairs (T := T) m hα.inv hβ.inv ua' ub' (hF hΦ) s1
  obtain ⟨jΨ, -⟩ := doubleTateIntegral_eq_setIntegral_tIdelePairs (T := T) m hα.inv hβ.inv ua' ub' (hF hΨ) s1
  rw [doubleTateIntegral_swapFourier_eq_setIntegral m hα hβ ua ub (sb K Ψ hΨ).1 s1, doubleTateIntegral_swapFourier_eq_setIntegral m hα hβ ua ub (sb K Φ hΦ).1 s1, eΦ, eΨ, P_eq m iΦ jΨ, mul_comm, P_eq m iΨ jΦ]
  exact setIntegral_congr_fun measurableSet_WW fun y hy => by
    show kp α β s y * FourierPairIdeleIntegral m T Φ Ψ y = kp α β s y * FourierPairIdeleIntegral m T Ψ Φ y
    rw [J_symm m hΦ hΨ sΦ sΨ hy]
end CyclicBaseChange.E.TateIntegralConvergence
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open TateIntegralConvergence
theorem doubleTateEulerProduct_of_voronoiSumProperties (sb : SchwartzTwoVariableClosure) (ws : VoronoiSumProperties) : DoubleTateEulerProduct := by
  intro L _ _ T m α β Φ hm uα uβ hΦ sΦ
  refine ⟨differentiableOn_doubleTateIntegral m T uα.1 uβ.1 uα.2.1 uβ.2.1 hΦ, fun a b ha => doubleTateIntegral_bounded_on_strip m T uα.1 uβ.1 uα.2.1 uβ.2.1 hΦ a b ha,
    fun s hs => euler ws m uα.1 uβ.1 uα.2.1 uβ.2.1 hΦ sΦ hs, fun Ψ hΨ sΨ s h0 h1 => exch sb m uα.1 uβ.1 uα.2.1 uβ.2.1 hΦ hΨ sΦ sΨ h0 h1⟩
end CyclicBaseChange.E
end
end
