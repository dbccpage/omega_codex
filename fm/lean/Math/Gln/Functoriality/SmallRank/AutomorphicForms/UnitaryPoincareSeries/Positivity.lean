import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.CosetIntegrals
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.UnipotentIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.FundamentalDomains
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct matL pF)

theorem stTest : StTest := fun E _ _ _ ι _ _ S α h => by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨hs, a, b, ha, hb, e⟩ := h
    refine ⟨?_, hs⟩
    rw [funext e]
    have cm : Continuous (matL : GL ι (AdeleRingProduct E) → _) :=
      continuous_pi fun i => continuous_pi fun j => (gl_entry_cont i j).fst
    exact (ha.continuous.comp (cm.comp continuous_subtype_val)).mul
      (hb.continuous.comp ((glMap_cont continuous_snd).comp continuous_subtype_val))
  | zero => exact ⟨continuous_zero, HasCompactSupport.zero⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, a.2.add b.2⟩
  | smul c _ _ a => exact ⟨a.1.const_smul c, a.2.smul_left (f := fun _ => c)⟩

theorem stPos : StPos := fun E _ _ _ n β hβ f hf hinv ⟨y0, hy0, hne⟩ => by
  have hμ := UnitaryConverseTheorem.CosetIntegralVanishing.haarAny_isHaar (ArchimedeanUnitarySubgroup E n)
  obtain ⟨a, ha⟩ : ∃ a : (OddUnitaryBorelRadical n (AdeleRingProduct E)).subgroupOf (ArchimedeanUnitarySubgroup E n), β (a.1 * ⟨y0, hy0⟩) ≠ 0 := by
    by_contra hc
    push Not at hc
    have := hβ.2 ⟨y0, hy0⟩
    simp [hc] at this
  have hfx : f (a.1 * (⟨y0, hy0⟩ : ArchimedeanUnitarySubgroup E n)).1 ≠ 0 := by
    intro h
    have e := hinv a.1.1 (Subgroup.mem_subgroupOf.1 a.2) a.1.2 y0 hy0
    have h' : f (a.1.1 * y0) = 0 := h
    rw [h', norm_zero] at e
    exact hne (norm_eq_zero.1 e.symm)
  have hU : IsOpen {y : ArchimedeanUnitarySubgroup E n | β y ≠ 0 ∧ f y.1 ≠ 0} :=
    (isOpen_ne_fun hβ.1 continuous_const).inter
      (isOpen_ne_fun (hf.comp continuous_subtype_val) continuous_const)
  have hm : Measurable fun y : ArchimedeanUnitarySubgroup E n => (β y : ℝ≥0∞) * ‖f y.1‖ₑ :=
    (ENNReal.continuous_coe.comp hβ.1).measurable.mul
      (hf.comp continuous_subtype_val).enorm.measurable
  have hpos := hU.measure_pos (haarAny (ArchimedeanUnitarySubgroup E n)) ⟨_, ha, hfx⟩
  refine ((lintegral_pos_iff_support hm).2 (hpos.trans_le (measure_mono ?_))).ne'
  rintro y ⟨h1, h2⟩
  simp [Function.mem_support, h1, h2]

theorem stCount : StCount := fun E _ _ _ n ψ hB hU hn hP S hS => by
  obtain ⟨-, -, hHt, hMt, -, -⟩ := hB
  have hH : StHt E (OddUnitaryIndex n) := hHt E (OddUnitaryIndex n)
  have hM : StMeas (unitaryDatumG E n) := hMt E _ _ (unitaryDatumG E n) hU
  have hΓ : ΓG E n = ΓU _ := hP.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨C0, r0, hc⟩ := hH.2.2.2.2
  have hcont : Continuous fun g : UnitaryLift.AdelicOddUnitary E n => UnitaryWhittaker.ht (E := E) (ι := OddUnitaryIndex n) g.1 := by
    exact hH.2.2.1.comp continuous_subtype_val
  obtain ⟨R0, hR0⟩ := (hS.image hcont).bddAbove
  obtain ⟨R, hR, R1⟩ : ∃ R : ℝ, (∀ s ∈ S, UnitaryWhittaker.ht s.1 ≤ R) ∧ 1 ≤ R :=
    ⟨max R0 1, fun s hs => (hR0 ⟨s, hs, rfl⟩).trans (le_max_left _ _), le_max_right _ _⟩
  have C00 : 0 ≤ C0 := by
    have h := (hc 1 le_rfl).2
    rw [Real.one_rpow, mul_one] at h
    exact (Nat.cast_nonneg _).trans h
  have hm : ∀ a b : UnitaryLift.AdelicOddUnitary E n, UnitaryWhittaker.ht (a * b).1 ≤ UnitaryWhittaker.ht a.1 * UnitaryWhittaker.ht b.1 := fun a b => hH.2.1 a.1 b.1
  have hi : ∀ a : UnitaryLift.AdelicOddUnitary E n, UnitaryWhittaker.ht (a⁻¹).1 = UnitaryWhittaker.ht a.1 := fun a => hM.1 a
  have h1 : ∀ a : UnitaryLift.AdelicOddUnitary E n, 1 ≤ UnitaryWhittaker.ht a.1 := fun a => hH.1 a.1
  refine ⟨C0 * (R ^ 2) ^ r0, 2 * r0, mul_nonneg C00 (by positivity), fun g y => ?_⟩
  set T : Set (ΓG E n) := {γ | g⁻¹ * (γ.1⁻¹ * y) ∈ S} with hT
  have e : (∑' γ : ΓG E n, {x | g⁻¹ * x ∈ S}.indicator (fun _ => (1 : ℝ≥0∞)) (γ.1⁻¹ * y)) =
      (T.encard : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one, tsum_subtype T (fun _ => (1 : ℝ≥0∞))]
    refine tsum_congr fun γ => ?_
    by_cases h : γ ∈ T
    · rw [indicator_of_mem h, indicator_of_mem (show γ.1⁻¹ * y ∈ {x | g⁻¹ * x ∈ S} from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show γ.1⁻¹ * y ∉ {x | g⁻¹ * x ∈ S} from h)]
  rw [e]
  rcases T.eq_empty_or_nonempty with h0 | ⟨γ0, h0⟩
  · simp [h0]
  have hg := h1 g
  set Q : ℝ := R ^ 2 * UnitaryWhittaker.ht g.1 ^ 2 with hQ
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ R1) (one_le_pow₀ hg)
  obtain ⟨hAf, hAc⟩ := hc Q hQ1
  have hex : ∀ γ : ΓG E n, ∃ a : GL (OddUnitaryIndex n) E, GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.φK E) a = (γ.1⁻¹ * γ0.1).1 := fun γ =>
    mem_ΓU.1 (hΓ ▸ mul_mem (inv_mem γ.2) γ0.2)
  choose f hf using hex
  have hle : T.encard ≤ {γ : GL (OddUnitaryIndex n) E | UnitaryWhittaker.ht (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.φK E) γ) ≤ Q}.encard := by
    refine Set.encard_le_encard_of_injOn (f := f) (fun γ hγ => ?_) (fun a _ b _ eab => ?_)
    · show UnitaryWhittaker.ht (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.φK E) (f γ)) ≤ Q
      rw [hf]
      have hs : UnitaryWhittaker.ht (g⁻¹ * (γ.1⁻¹ * y)).1 ≤ R := hR _ hγ
      have hs0 : UnitaryWhittaker.ht (g⁻¹ * (γ0.1⁻¹ * y)).1 ≤ R := hR _ h0
      have eq : γ.1⁻¹ * γ0.1 = g * (g⁻¹ * (γ.1⁻¹ * y)) * (g⁻¹ * (γ0.1⁻¹ * y))⁻¹ * g⁻¹ := by group
      rw [eq]
      refine (hm _ _).trans ?_
      rw [hi g]
      have b1 := hm (g * (g⁻¹ * (γ.1⁻¹ * y))) (g⁻¹ * (γ0.1⁻¹ * y))⁻¹
      rw [hi] at b1
      have b2 := hm g (g⁻¹ * (γ.1⁻¹ * y))
      have c1 : UnitaryWhittaker.ht (g * (g⁻¹ * (γ.1⁻¹ * y))).1 ≤ UnitaryWhittaker.ht g.1 * R :=
        b2.trans (mul_le_mul_of_nonneg_left hs (by linarith))
      have c2 : UnitaryWhittaker.ht (g * (g⁻¹ * (γ.1⁻¹ * y)) * (g⁻¹ * (γ0.1⁻¹ * y))⁻¹).1 ≤ UnitaryWhittaker.ht g.1 * R * R :=
        b1.trans (mul_le_mul c1 hs0 (by linarith [h1 (g⁻¹ * (γ0.1⁻¹ * y))]) (by nlinarith))
      calc _ ≤ UnitaryWhittaker.ht g.1 * R * R * UnitaryWhittaker.ht g.1 := mul_le_mul_of_nonneg_right c2 (by linarith)
        _ = Q := by rw [hQ]; ring
    · have e2 : a.1⁻¹ * γ0.1 = b.1⁻¹ * γ0.1 := by
        apply Subtype.ext
        rw [← hf a, ← hf b, eab]
      exact Subtype.ext (inv_injective (mul_right_cancel e2))
  have hpow : Q ^ r0 = (R ^ 2) ^ r0 * UnitaryWhittaker.ht g.1 ^ (2 * r0) := by
    rw [hQ, Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul (by linarith)]
    norm_num
  calc (T.encard : ℝ≥0∞) ≤ (({γ : GL (OddUnitaryIndex n) E | UnitaryWhittaker.ht (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.φK E) γ) ≤ Q}.encard : ℕ∞) : ℝ≥0∞) := by
        exact_mod_cast hle
    _ = (({γ : GL (OddUnitaryIndex n) E | UnitaryWhittaker.ht (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.φK E) γ) ≤ Q}.ncard : ℕ) : ℝ≥0∞) := by
        rw [← hAf.cast_ncard_eq]; rfl
    _ = ENNReal.ofReal ({γ : GL (OddUnitaryIndex n) E | UnitaryWhittaker.ht (GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.φK E) γ) ≤ Q}.ncard : ℝ) :=
        (ENNReal.ofReal_natCast _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hAc.trans (le_of_eq (by rw [hpow]; ring)))
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingRepresentatives
open SymplecticTransfer UnitaryLift UnitaryWhittaker SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem sfin {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] : SFinite μ := inferInstance

theorem mat_rationalEmbedding (g : GG n E) : UnitaryLift.mat (rationalPointsToAdelic₂ g) = (UnitaryLift.mat g).map (φK E) := rfl

theorem rationalEmbedding_injective₃ : Function.Injective (rationalPointsToAdelic₂ (E := E) (n := n)) := fun g h e => Subtype.ext (Units.ext (by
  ext a b; exact (φK E).injective (congrFun₂ (congrArg (fun g => UnitaryLift.mat g) e) a b)))

theorem rationalEmbedding_mem_NG_iff {x : GG n E} : rationalPointsToAdelic₂ x ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) ↔ x ∈ OddUnitaryBorelRadical n E := by
  refine ⟨fun h => UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.mem_NG_iff_rad.2 fun a b e => (φK E).injective ?_, fun h => UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.mem_NG_iff_rad.2 fun a b e => ?_⟩
  · have := UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.mem_NG_iff_rad.1 h a b e
    rw [mat_rationalEmbedding, map_apply] at this
    rw [this, one_apply, one_apply]; split_ifs <;> simp
  · have := UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.mem_NG_iff_rad.1 h a b e
    rw [mat_rationalEmbedding, map_apply, this, one_apply, one_apply]; split_ifs <;> simp

theorem repsOf {Rp : Set (GG n E)} (h : IsUnipotentCosetTransversal Rp) :
    RepsOf (ΓG E n) (OddUnitaryBorelRadical n (AdeleRingProduct E)) fun γ : Rp => rationalPointsToAdelic₂ γ.1 := by
  refine ⟨fun γ => ⟨_, rfl⟩, fun g hg => ?_⟩
  obtain ⟨γ, rfl⟩ := hg
  obtain ⟨r, ⟨h1, x, hx, e⟩, hu⟩ := h γ
  simp only [← map_inv, ← map_mul, rationalEmbedding_mem_NG_iff]
  exact ⟨⟨r, h1⟩, by simpa [e] using hx, fun r' hr' => Subtype.ext (hu _ ⟨r'.2, _, hr', by simp⟩)⟩
end UnitaryConverseTheorem.UnfoldingRepresentatives
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker UnitaryConverseTheorem.UnfoldingRepresentatives UnitaryConverseTheorem.CosetIntegralVanishing
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)

theorem stConv : StConv := by
  intro E _ _ _ n ψ base hU hn hP μ hμ DN hDN hDNm Rp hR w α wc wN wi ac as hcv
  have : SigmaCompactSpace (UnitaryLift.AdelicOddUnitary E n) := inferInstance
  have : IsLocallyFiniteMeasure μ := inferInstance
  have : SigmaFinite μ := inferInstance
  have : SFinite μ := sfin μ
  have hcv' : ∀ g, ∫ x, α x * w (g * x) ∂μ = w g := fun g => congrFun hcv g
  have hcnt := stCount E n ψ base hU hn hP
  have p : UnfoldingRepresentatives.P μ (ΓG E n) (OddUnitaryBorelRadical n (AdeleRingProduct E)) (fun γ : Rp => rationalPointsToAdelic₂ γ.1) DN w α (fun g => UnitaryWhittaker.ht g.1) :=
    ⟨repsOf hR, hDN, wc, wN, wi, ac, as, hcv', fun S hS => hcnt S hS⟩
  intro A
  refine ⟨A_summable p, A_cont p, fun γ hγ g => A_inv p hγ g, funext fun g => ?_, fun K hK => ?_,
    fun v m0 mc ms hm g => ?_⟩
  · exact A_swap p μ ac as continuous_id hcv' g
  · obtain ⟨B, e, hB, h⟩ := A_loc p hK
    exact ⟨B, e, hB, h⟩
  · have := haarAny_isHaar (LocalOddUnitary n v)
    exact A_swap p (haarAny _) mc ms (Pl.jVh_cont v) hm g
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
  {wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ} {σ0 : Sigma0 ψ n κ}
def uI (wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ) (h : ℝ → ℂ) (g : UnitaryLift.AdelicOddUnitary E n) : ℂ := ∫ τ, h τ * fp wv τ g
theorem wI_eq_w_mul_uI (t : ArchimedeanTestVectors σ0) (h : ℝ → ℂ) (g : UnitaryLift.AdelicOddUnitary E n) : t.wI wv h g = t.w g * uI wv h g := rfl
variable (hPl : PlaceDecomposition ψ n) (hw : IsLocalFunctionFamily ψ wv)
include hPl hw
theorem fp_W : ∃ W : Set (UnitaryLift.AdelicOddUnitary E n), IsOpen W ∧ (1 : UnitaryLift.AdelicOddUnitary E n) ∈ W ∧ ∀ τ g, ∀ z ∈ W, fp wv τ (g * z) = fp wv τ g := by
  obtain ⟨-, -, ⟨J, hJo, hJ⟩, hGi, -⟩ := stFp E n ψ wv hPl hw
  refine ⟨Pl.eProd '' (univ ×ˢ (J : Set (FiniteAdelicSubgroup E n))), Pl.eProd.toHomeomorph.isOpenMap _ (isOpen_univ.prod hJo),
    ⟨(1, 1), ⟨trivial, J.one_mem⟩, map_one _⟩, ?_⟩
  rintro τ g _ ⟨⟨y, j⟩, ⟨-, hj⟩, rfl⟩
  rw [Pl.eProd_apply, ← mul_assoc, hJ τ _ j hj, hGi τ g y.1 y.2]
theorem continuous_uI (h : ℝ → ℂ) : Continuous (uI wv h) := by
  obtain ⟨W, hWo, hW1, hW⟩ := fp_W hPl hw
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [(hWo.preimage (continuous_const_mul x⁻¹)).mem_nhds
    (show x⁻¹ * x ∈ W by rw [inv_mul_cancel]; exact hW1)] with y hy
  rw [← mul_inv_cancel_left x y]
  exact integral_congr_ae (ae_of_all _ fun τ => by beta_reduce; rw [hW τ x (x⁻¹ * y) hy])
theorem uI_mul_of_mem_Ginf (h : ℝ → ℂ) (g : UnitaryLift.AdelicOddUnitary E n) {y : UnitaryLift.AdelicOddUnitary E n} (hy : y ∈ ArchimedeanUnitarySubgroup E n) : uI wv h (g * y) = uI wv h g := by
  obtain ⟨-, -, -, hGi, -⟩ := stFp E n ψ wv hPl hw
  exact integral_congr_ae (ae_of_all _ fun τ => by beta_reduce; rw [hGi τ g y hy])
theorem exists_open_subgroup_uI_mul_eq : ∃ J : Subgroup (FiniteAdelicSubgroup E n), IsOpen (J : Set (FiniteAdelicSubgroup E n)) ∧
    ∀ h : ℝ → ℂ, ∀ g, ∀ j ∈ J, uI wv h (g * j.1) = uI wv h g := by
  obtain ⟨-, -, ⟨J, hJo, hJ⟩, -⟩ := stFp E n ψ wv hPl hw
  exact ⟨J, hJo, fun h g j hj => integral_congr_ae (ae_of_all _ fun τ => by beta_reduce; rw [hJ τ g j hj])⟩
theorem uI_unipotent_mul (h : ℝ → ℂ) {u : UnitaryLift.AdelicOddUnitary E n} (hu : u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (g : UnitaryLift.AdelicOddUnitary E n) :
    uI wv h (u * g) = (∏ᶠ v, semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument (pV v u))) * uI wv h g := by
  obtain ⟨-, -, -, -, -, -, -, hN, -⟩ := stFp E n ψ wv hPl hw
  rw [uI, uI, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun τ => by beta_reduce; rw [hN τ u hu g]; ring)
omit hw in
theorem iP_mem_NG {u : UnitaryLift.AdelicOddUnitary E n} (hu : u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) : Pl.iP u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) :=
  UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.mem_NG_iff_rad.2 fun a b hab => Pl.adele_ext_components₂ (fun x => by
    have := UnitaryConverseTheorem.UnipotentIntegralDecay.mem_semilocalNorm_iff_rad.1 (UnitaryConverseTheorem.UnipotentIntegralDecay.pC_mem_NR_of_mem_NG hu x) a b hab
    rw [← Pl.complexProjection_infiniteEmbedding (fun w => archimedeanProjection w u) x] at this
    exact this.trans (UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.one_ap _ a b).symm) fun v => by
    have := congrArg (fun g => UnitaryLift.mat g a b) (Pl.localProjection_infiniteEmbedding (fun w => archimedeanProjection w u) v)
    exact this.trans (UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.one_ap _ a b).symm
omit hw in
theorem tw_N (t : ArchimedeanTestVectors σ0) (heq : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g)
    {u : UnitaryLift.AdelicOddUnitary E n} (hu : u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (g : UnitaryLift.AdelicOddUnitary E n) : t.w (u * g) = (∏ x, ψ.re x (archimedeanProjection x u)) * t.w g := by
  have h1 : Pl.iP u ∈ ArchimedeanUnitarySubgroup E n := Pl.complexPlacesEmbedding_mem _
  have h2 := iP_mem_NG hPl hu
  have e : u * g = Pl.iP u * ((Pl.iP u)⁻¹ * u * g) := by group
  have e2 : t.w ((Pl.iP u)⁻¹ * u * g) = t.w g := by
    simp only [ArchimedeanTestVectors.w, map_mul, map_inv, Pl.iP, Pl.complexProjection_infiniteEmbedding, inv_mul_cancel, one_mul]
  rw [e, heq _ h2 h1, e2, UnitaryConverseTheorem.UnipotentIntegralDecay.chi_inf hPl h2 h1]
  simp only [Pl.iP, Pl.complexProjection_infiniteEmbedding]
theorem wI_unipotent_mul (t : ArchimedeanTestVectors σ0) (heq : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g)
    (h : ℝ → ℂ) {u : UnitaryLift.AdelicOddUnitary E n} (hu : u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (g : UnitaryLift.AdelicOddUnitary E n) :
    t.wI wv h (u * g) = ψ.χ (UnitaryLift.whittakerArgument u) * t.wI wv h g := by
  rw [wI_eq_w_mul_uI, wI_eq_w_mul_uI, tw_N hPl t heq hu, uI_unipotent_mul hPl hw h hu, hPl.2.2.2.2.2.2.2.2.1 u hu]
  ring
theorem wI_rational_unipotent_mul (t : ArchimedeanTestVectors σ0) (heq : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g)
    (h : ℝ → ℂ) {δ : UnitaryLift.AdelicOddUnitary E n} (hδ : δ ∈ ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) (g : UnitaryLift.AdelicOddUnitary E n) :
    t.wI wv h (δ * g) = t.wI wv h g := by
  rw [wI_unipotent_mul hPl hw t heq h (Subgroup.mem_inf.1 hδ).2, UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.chi_rat (Subgroup.mem_inf.1 hδ).1, one_mul]
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
  {wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ} {σ0 : Sigma0 ψ n κ}
theorem norm_fp {ι : Type} {f : ι → ℂ} (hf : (mulSupport f).Finite) :
    ‖∏ᶠ i, ((‖f i‖ : ℝ) : ℂ)‖ = ‖∏ᶠ i, f i‖ := by
  rw [finprod_eq_prod f hf, finprod_eq_prod_of_mulSupport_subset (s := hf.toFinset) _ (fun i hi => by
    rw [Set.Finite.coe_toFinset]; intro h1; apply hi; simp [h1]), norm_prod, norm_prod]
  exact Finset.prod_congr rfl fun i _ => by simp
theorem enorm_ofReal_norm (z : ℂ) : ‖((‖z‖ : ℝ) : ℂ)‖ₑ = ‖z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, norm_norm]
variable (hPl : PlaceDecomposition ψ n) (hw : IsLocalFunctionFamily ψ wv)
include hPl hw
theorem L1_fp (hEu : EulerG E n) (μ : Measure (UnitaryLift.AdelicOddUnitary E n)) (hμ : μ.IsHaarMeasure) {DN : Set (UnitaryLift.AdelicOddUnitary E n)}
    (hDN : IsSubgroupFundamentalDomain (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) DN μ) {β : ArchimedeanUnitarySubgroup E n → NNReal} (hβ : IsArchimedeanBruhatFunction β) (t : ArchimedeanTestVectors σ0)
    (tc : Continuous t.w) (heq : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g)
    (hL : ∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖t.w y.1‖ₑ ∂haarAny _ < ⊤) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ τ, ∫⁻ g in DN, ‖t.w g‖ₑ * ‖fp wv τ g‖ₑ ∂μ ≤ K := by
  obtain ⟨c, hc, H⟩ := hEu μ DN β hμ hDN hβ.1 hβ.2
  obtain ⟨B, hB1, hBs, hB⟩ := hw.bd
  obtain ⟨T0, hT0⟩ := exists_T0 hw
  obtain ⟨-, -, -, -, hsupp, -⟩ := stFp E n ψ wv hPl hw
  refine ⟨ENNReal.ofReal c * (∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖t.w y.1‖ₑ ∂haarAny _) * ENNReal.ofReal (∏' v, B v),
    by finiteness, fun τ => ?_⟩
  set f : UnitaryLift.AdelicOddUnitary E n → ℂ := fun g => ((‖t.w g‖ : ℝ) : ℂ)
  set F : ∀ v : V E, LocalOddUnitary n v → ℂ := fun v z => ((‖wv τ v z‖ : ℝ) : ℂ)
  have H2 := (H (fun g => f g * ∏ᶠ v, F v (pV v g)) f F
    ((Complex.continuous_ofReal.comp (continuous_norm.comp tc)).comp continuous_subtype_val)
    (fun u hu hu' y hy => by simp only [f, heq u hu hu' y, norm_mul, ψ.ps.nrm, one_mul])
    (fun v => Complex.continuous_ofReal.comp (continuous_norm.comp (continuous_wv_of_Fw hw τ v)))
    (fun v u hu g => by simp only [F, hw.eqv τ v u hu g, norm_mul, norm_localAddChar, one_mul])
    (Filter.eventually_cofinite.2 (T0.finite_toSet.subset fun v hv => by
      by_contra c
      exact hv ⟨by simp [F, (hT0 v c τ).1], fun k hk => funext fun g => by
        show ((‖wv τ v (g * k)‖ : ℝ) : ℂ) = ‖wv τ v g‖
        rw [show wv τ v (g * k) = wv τ v g from congrFun ((hT0 v c τ).2 k hk) g]⟩))
    (fun y hy x hx => by
      congr 1
      · simp only [f]
        congr 2
        simp only [ArchimedeanTestVectors.w, map_mul, Pl.mem_finiteAdelicSubgroup.1 hx, mul_one]
      · exact finprod_congr fun v => by rw [map_mul, Pl.mem_archimedeanSubgroup_iff₂.1 hy v, one_mul])).2 B
    (fun v => by
      have : doubleCosetNormIntegral (OddUnitaryBorelRadical n (SemilocalCompletion v)) (OddUnitaryIntegralPoints n v) (F v) = doubleCosetNormIntegral (OddUnitaryBorelRadical n (SemilocalCompletion v)) (OddUnitaryIntegralPoints n v) (wv τ v) := by
        unfold doubleCosetNormIntegral; simp only [F, enorm_ofReal_norm]
      rw [this]; exact hB τ v) hB1 hBs
  refine le_trans (le_of_eq (lintegral_congr fun g => ?_)) (H2.trans (le_of_eq ?_))
  · rw [enorm_mul, enorm_ofReal_norm, ← ofReal_norm (∏ᶠ v, F v (pV v g)), norm_fp (hsupp τ g), ofReal_norm]
    rfl
  · congr 2
    exact lintegral_congr fun y => by rw [enorm_ofReal_norm]
set_option synthInstance.maxHeartbeats 400000 in
theorem L1_joint (hEu : EulerG E n) (μ : Measure (UnitaryLift.AdelicOddUnitary E n)) (hμ : μ.IsHaarMeasure) {DN : Set (UnitaryLift.AdelicOddUnitary E n)}
    (hDN : IsSubgroupFundamentalDomain (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) DN μ) {β : ArchimedeanUnitarySubgroup E n → NNReal} (hβ : IsArchimedeanBruhatFunction β) (t : ArchimedeanTestVectors σ0)
    (tc : Continuous t.w) (heq : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g)
    (hL : ∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖t.w y.1‖ₑ ∂haarAny _ < ⊤) {h : ℝ → ℂ} (hh : Integrable h) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∫⁻ g in DN, (∫⁻ τ, ‖h τ‖ₑ * (‖t.w g‖ₑ * ‖fp wv τ g‖ₑ)) ∂μ ≤ K ∧
      ∫⁻ g in DN, ‖t.wI wv h g‖ₑ ∂μ ≤ K := by
  obtain ⟨K, hK, hb⟩ := L1_fp hPl hw hEu μ hμ hDN hβ t tc heq hL
  obtain ⟨-, hc, -⟩ := stFp E n ψ wv hPl hw
  have := hμ
  have : SigmaFinite μ := inferInstance
  have : SigmaFinite (μ.restrict DN) := Restrict.sigmaFinite μ DN
  have hm : AEMeasurable (Function.uncurry fun (g : UnitaryLift.AdelicOddUnitary E n) (τ : ℝ) => ‖h τ‖ₑ * (‖t.w g‖ₑ * ‖fp wv τ g‖ₑ))
      ((μ.restrict DN).prod volume) :=
    (hh.1.aemeasurable.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      ((tc.comp continuous_fst).measurable.enorm.mul (hc.comp continuous_swap).measurable.enorm).aemeasurable
  have e : ∫⁻ g in DN, (∫⁻ τ, ‖h τ‖ₑ * (‖t.w g‖ₑ * ‖fp wv τ g‖ₑ)) ∂μ ≤ (∫⁻ τ, ‖h τ‖ₑ) * K := by
    rw [lintegral_lintegral_swap hm]
    calc _ = ∫⁻ τ, ‖h τ‖ₑ * ∫⁻ g in DN, ‖t.w g‖ₑ * ‖fp wv τ g‖ₑ ∂μ := lintegral_congr fun τ =>
            lintegral_const_mul' _ _ enorm_ne_top
      _ ≤ ∫⁻ τ, ‖h τ‖ₑ * K := lintegral_mono fun τ => by gcongr; exact hb τ
      _ = _ := lintegral_mul_const' _ _ hK
  refine ⟨(∫⁻ τ, ‖h τ‖ₑ) * K, ENNReal.mul_ne_top hh.2.ne hK, e, le_trans (lintegral_mono fun g => ?_) e⟩
  rw [wI_eq_w_mul_uI, enorm_mul, uI]
  calc ‖t.w g‖ₑ * ‖∫ τ, h τ * fp wv τ g‖ₑ ≤ ‖t.w g‖ₑ * ∫⁻ τ, ‖h τ * fp wv τ g‖ₑ := by
        gcongr; exact enorm_integral_le_lintegral_enorm _
    _ = _ := by
        rw [← lintegral_const_mul' _ _ enorm_ne_top]
        exact lintegral_congr fun τ => by rw [enorm_mul]; ring
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E}
def Pw (W : ∀ v : V E, LocalOddUnitary n v → ℂ) (g : UnitaryLift.AdelicOddUnitary E n) : ℂ := ∏ᶠ v, W v (pV v g)
variable (hPl : PlaceDecomposition ψ n)
include hPl
theorem fin_supp {F : ∀ v : V E, LocalOddUnitary n v → ℂ} (hF : ∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary (F v)) (g : UnitaryLift.AdelicOddUnitary E n) :
    (mulSupport fun v => F v (pV v g)).Finite := by
  classical
  obtain ⟨R, hR, hK⟩ := hPl.2.2.2.2.2.1
  obtain h := Filter.eventually_cofinite.1 hF
  refine ((h.toFinset ∪ UnitaryWhittaker.UnitaryEulerProduct.bad R (finiteAdelicPart g)).finite_toSet).subset fun v hv => ?_
  by_contra c
  simp only [Finset.coe_union, mem_union, Set.Finite.coe_toFinset, mem_setOf_eq, not_or, not_not] at c
  apply hv
  have hk : pV v g ∈ OddUnitaryIntegralPoints n v := by
    rw [← pV_finP_eq g v, ← hR, ← hK v]
    exact UnitaryWhittaker.UnitaryEulerProduct.mem_boxOutside_of_bad_subset R (finiteAdelicPart g) _ subset_rfl v (by simpa using c.2)
  exact sph_one c.1 hk
theorem Pw_eq_Pw_finP (W : ∀ v : V E, LocalOddUnitary n v → ℂ) (g : UnitaryLift.AdelicOddUnitary E n) : Pw W g = Pw W (finiteAdelicPart g).1 := by
  simp only [Pw, pV_finP_eq]
theorem Pw_mul_of_mem_Ginf (W : ∀ v : V E, LocalOddUnitary n v → ℂ) {y : UnitaryLift.AdelicOddUnitary E n} (hy : y ∈ ArchimedeanUnitarySubgroup E n) (g : UnitaryLift.AdelicOddUnitary E n) :
    Pw W (y * g) = Pw W g := by
  simp only [Pw, map_mul, Pl.mem_archimedeanSubgroup_iff₂.1 hy, one_mul]
theorem fac_data {Wf WR : UnitaryLift.AdelicOddUnitary E n → ℂ} {W : ∀ v : V E, LocalOddUnitary n v → ℂ}
    (hWφ : ∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ x ∈ FiniteAdelicSubgroup E n, Wf (g * x) = WR g * Pw W x) (hne : Wf ≠ 0) :
    ∃ y0 ∈ ArchimedeanUnitarySubgroup E n, ∃ x0 ∈ FiniteAdelicSubgroup E n, WR y0 ≠ 0 ∧ Pw W x0 ≠ 0 ∧
      (∀ y ∈ ArchimedeanUnitarySubgroup E n, WR y = Wf (y * x0) / Pw W x0) ∧ ∀ g, Pw W g = Wf (y0 * (finiteAdelicPart g).1) / WR y0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hne
  have e : g = Pl.iP g * (finiteAdelicPart g).1 := by simp [finiteAdelicPart]
  have h1 := hWφ (Pl.iP g) (Pl.complexPlacesEmbedding_mem _) (finiteAdelicPart g).1 (finiteAdelicPart g).2
  rw [← e] at h1
  rw [h1] at hg
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hg
  refine ⟨Pl.iP g, Pl.complexPlacesEmbedding_mem _, (finiteAdelicPart g).1, (finiteAdelicPart g).2, a, b, fun y hy => ?_, fun g' => ?_⟩
  · rw [hWφ y hy _ (finiteAdelicPart g).2, mul_div_cancel_right₀ _ b]
  · rw [hWφ (Pl.iP g) (Pl.complexPlacesEmbedding_mem _) (finiteAdelicPart g').1 (finiteAdelicPart g').2, mul_div_cancel_left₀ _ a, ← Pw_eq_Pw_finP hPl]
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
  {wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ} {σ0 : Sigma0 ψ n κ}
def EulerFactorisationWith (μ : Measure (UnitaryLift.AdelicOddUnitary E n)) (DN : Set (UnitaryLift.AdelicOddUnitary E n)) (β : ArchimedeanUnitarySubgroup E n → NNReal) (c : ℝ) : Prop :=
  ∀ (Φ f : UnitaryLift.AdelicOddUnitary E n → ℂ) (F : ∀ v : V E, LocalOddUnitary n v → ℂ), Continuous (fun y : ArchimedeanUnitarySubgroup E n => f y.1) →
    (∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), u ∈ ArchimedeanUnitarySubgroup E n → ∀ y ∈ ArchimedeanUnitarySubgroup E n, f (u * y) = f y) → (∀ v, Continuous (F v)) →
    (∀ v, ∀ u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, F v (u * g) = F v g) → (∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary (F v)) →
    (∀ y ∈ ArchimedeanUnitarySubgroup E n, ∀ x ∈ FiniteAdelicSubgroup E n, Φ (y * x) = f y * ∏ᶠ v, F v (pV v x)) →
    (IntegrableOn Φ DN μ → (∃ y ∈ ArchimedeanUnitarySubgroup E n, f y ≠ 0) → (∀ v, F v ≠ 0) →
      Integrable (fun y : ArchimedeanUnitarySubgroup E n => (β y : ℝ) * f y.1) (haarAny _) ∧ (∀ v, doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (F v) < ⊤) ∧
      ∃ a, HasProd (fun v => doubleCosetIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (F v)) a ∧
        ∫ g in DN, Φ g ∂μ = c * (∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * f y.1 ∂haarAny _) * a) ∧
    ∀ B : V E → ℝ, (∀ v, doubleCosetNormIntegral (OddUnitaryBorelRadical n _) (OddUnitaryIntegralPoints n v) (F v) ≤ ENNReal.ofReal (B v)) → (∀ v, 1 ≤ B v) →
      (Summable fun v => B v - 1) →
      ∫⁻ g in DN, ‖Φ g‖ₑ ∂μ ≤ ENNReal.ofReal c * (∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖f y.1‖ₑ ∂haarAny _) * ENNReal.ofReal (∏' v, B v)
theorem continuous_local_of_fSmooth {v : V E} {f : LocalOddUnitary n v → ℂ} (h : FSmooth f) : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [(h.preimage (continuous_const_mul x⁻¹)).mem_nhds
    (show x⁻¹ * x ∈ {k | rt k f = f} by rw [inv_mul_cancel]; funext g; simp [rt])] with y hy
  rw [← mul_inv_cancel_left x y]; exact congrFun hy x
theorem hasProd_zero {ι : Type} {f : ι → ℂ} {i : ι} (h : f i = 0) : HasProd f 0 := by
  classical
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
  exact (Finset.prod_eq_zero (Finset.singleton_subset_iff.1 hs) h).symm
theorem quotientIntegral_zero {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (N K : Subgroup G) :
    doubleCosetIntegral N K (fun _ => (0 : ℂ)) = 0 := by simp [doubleCosetIntegral]
theorem fp_zero {ι : Type} {f : ι → ℂ} (hf : (mulSupport f).Finite) {i : ι} (h : f i = 0) : ∏ᶠ j, f j = 0 := by
  rw [finprod_eq_prod f hf]
  exact Finset.prod_eq_zero ((Set.Finite.mem_toFinset _).2 (by simp [h])) h
variable (hPl : PlaceDecomposition ψ n) (hw : IsLocalFunctionFamily ψ wv)
include hPl hw
theorem F_facts {W : ∀ v : V E, LocalOddUnitary n v → ℂ}
    (hW : ∀ v, FSmooth (W v) ∧ IsUnitaryWhittakerFunction (ψ.at v) (W v) ∧ ∃ C, ∀ g, ‖W v g‖ ≤ C) (hsph : ∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary (W v))
    (τ : ℝ) : (∀ v, Continuous fun x => W v x * wv τ v x) ∧
      (∀ v, ∀ u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, W v (u * g) * wv τ v (u * g) = W v g * wv τ v g) ∧
      (∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary fun x => W v x * wv τ v x) ∧
      ∀ g, Pw W g * fp wv τ g = ∏ᶠ v, W v (pV v g) * wv τ v (pV v g) := by
  obtain ⟨T0, hT0⟩ := exists_T0 hw
  obtain ⟨-, -, -, -, hsupp, -⟩ := stFp E n ψ wv hPl hw
  refine ⟨fun v => (continuous_local_of_fSmooth (hW v).1).mul (continuous_wv_of_Fw hw τ v), fun v u hu g => ?_, ?_, fun g => ?_⟩
  · rw [(hW v).2.1 u hu g, hw.eqv τ v u hu g]
    have : semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument u) ≠ 0 := fun e => by simpa [e] using norm_localAddChar (ψ.at v) (UnitaryLift.whittakerArgument u)
    field_simp
  · filter_upwards [hsph, Filter.eventually_cofinite.2 (T0.finite_toSet.subset fun v hv => by
      by_contra c; exact hv (hT0 v c τ))] with v h1 h2
    refine ⟨by simp [h1.1, h2.1], fun k hk => funext fun g => ?_⟩
    show W v (g * k) * wv τ v (g * k) = W v g * wv τ v g
    rw [show W v (g * k) = W v g from congrFun (h1.2 k hk) g, show wv τ v (g * k) = wv τ v g from congrFun (h2.2 k hk) g]
  · exact (finprod_mul_distrib (fin_supp hPl hsph g) (hsupp τ g)).symm
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
  {wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ} {σ0 : Sigma0 ψ n κ}
theorem intOn_of {μ : Measure (UnitaryLift.AdelicOddUnitary E n)} {DN : Set (UnitaryLift.AdelicOddUnitary E n)} {Φ : UnitaryLift.AdelicOddUnitary E n → ℂ} {a b : UnitaryLift.AdelicOddUnitary E n → ℂ}
    (hm : Continuous Φ) {M K : ℝ≥0∞} (hb : ∀ g, ‖Φ g‖ₑ ≤ M * (‖a g‖ₑ * ‖b g‖ₑ))
    (hK : ∫⁻ g in DN, ‖a g‖ₑ * ‖b g‖ₑ ∂μ ≤ K) (hK' : K ≠ ⊤) (hM : M ≠ ⊤) : IntegrableOn Φ DN μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc _ ≤ ∫⁻ g in DN, M * (‖a g‖ₑ * ‖b g‖ₑ) ∂μ := lintegral_mono hb
    _ ≤ M * K := by rw [lintegral_const_mul' _ _ hM]; gcongr
    _ < ⊤ := ENNReal.mul_lt_top hM.lt_top hK'.lt_top
theorem continuous_finiteAdelicPart : Continuous (finiteAdelicPart (E := E) (n := n)) :=
  (Pl.continuous_infinitePart.inv.mul continuous_id).subtype_mk _
theorem eq_iP_mul_finP (g : UnitaryLift.AdelicOddUnitary E n) : g = Pl.iP g * (finiteAdelicPart g).1 := by simp [finiteAdelicPart]
theorem w_archimedeanPart (t : ArchimedeanTestVectors σ0) (g : UnitaryLift.AdelicOddUnitary E n) : t.w (Pl.iP g) = t.w g := by simp only [ArchimedeanTestVectors.w, Pl.iP, Pl.complexProjection_infiniteEmbedding]
theorem tw_fin (t : ArchimedeanTestVectors σ0) {x : UnitaryLift.AdelicOddUnitary E n} (hx : x ∈ FiniteAdelicSubgroup E n) (y : UnitaryLift.AdelicOddUnitary E n) : t.w (y * x) = t.w y := by
  simp only [ArchimedeanTestVectors.w, map_mul, Pl.mem_finiteAdelicSubgroup.1 hx, mul_one]
theorem fp_inf {y : UnitaryLift.AdelicOddUnitary E n} (hy : y ∈ ArchimedeanUnitarySubgroup E n) (τ : ℝ) (g : UnitaryLift.AdelicOddUnitary E n) : fp wv τ (y * g) = fp wv τ g := by
  simp only [fp, map_mul, Pl.mem_archimedeanSubgroup_iff₂.1 hy, one_mul]
variable (hPl : PlaceDecomposition ψ n) (hw : IsLocalFunctionFamily ψ wv)
include hPl hw
theorem euler_tau (hEu : EulerG E n) {μ : Measure (UnitaryLift.AdelicOddUnitary E n)} (hμ : μ.IsHaarMeasure) {DN : Set (UnitaryLift.AdelicOddUnitary E n)}
    (hDN : IsSubgroupFundamentalDomain (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) DN μ) {β : ArchimedeanUnitarySubgroup E n → NNReal} (hβ : IsArchimedeanBruhatFunction β) {c : ℝ} (H : EulerFactorisationWith μ DN β c)
    (t t' : ArchimedeanTestVectors σ0) (tc : Continuous t.w) (tc' : Continuous t'.w)
    (heq : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g)
    (heq' : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t'.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t'.w g)
    (hL : ∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖t.w y.1‖ₑ ∂haarAny _ < ⊤) (hL' : ∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖t'.w y.1‖ₑ ∂haarAny _ < ⊤)
    (ht' : t'.w ≠ 0) {Wf WR : UnitaryLift.AdelicOddUnitary E n → ℂ} {W : ∀ v : V E, LocalOddUnitary n v → ℂ} (hWc : Continuous Wf) {C : ℝ}
    (hWb : ∀ g, ‖Wf g‖ ≤ C) (hWN : ∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g, Wf (u * g) = (ψ.χ (UnitaryLift.whittakerArgument u))⁻¹ * Wf g)
    (hWφ : ∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ x ∈ FiniteAdelicSubgroup E n, Wf (g * x) = WR g * Pw W x) (hne : Wf ≠ 0)
    (hW : ∀ v, FSmooth (W v) ∧ IsUnitaryWhittakerFunction (ψ.at v) (W v) ∧ ∃ C, ∀ g, ‖W v g‖ ≤ C) (hsph : ∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary (W v))
    (τ : ℝ) : Multipliable (fun v => OddUnitaryWhittakerIntegral (W v) (wv τ v)) ∧
      ∫ g in DN, t.w g * Wf g * fp wv τ g ∂μ =
        c * (∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * (WR y.1 * t.w y.1) ∂haarAny _) * ∏' v, OddUnitaryWhittakerIntegral (W v) (wv τ v) ∧
      ∫ g in DN, ((‖t'.w g‖ : ℝ) : ℂ) * (Pw W g * fp wv τ g) ∂μ =
        c * (∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * ((‖t'.w y.1‖ : ℝ) : ℂ) ∂haarAny _) * ∏' v, OddUnitaryWhittakerIntegral (W v) (wv τ v) := by
  obtain ⟨y0, hy0, x0, hx0, hWR0, hP0, hWReq, hPeq⟩ := fac_data hPl hWφ hne
  have Pc : Continuous (Pw W) := by
    have : Pw W = fun g => Wf (y0 * (finiteAdelicPart g).1) / WR y0 := funext hPeq
    rw [this]; exact (hWc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_finiteAdelicPart))).div_const _
  have Pb : ∀ g, ‖Pw W g‖ₑ ≤ ENNReal.ofReal (C / ‖WR y0‖) := fun g => by
    rw [← ofReal_norm, hPeq, norm_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hWb _) (norm_nonneg _))
  obtain ⟨hFc, hFN, hFs, hPF⟩ := F_facts hPl hw hW hsph τ
  obtain ⟨-, hfpc, -⟩ := stFp E n ψ wv hPl hw
  have fpc : Continuous (fp wv τ) := hfpc.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K', hK', hb'⟩ := L1_fp hPl hw hEu μ hμ hDN hβ t' tc' heq' hL'
  obtain ⟨K, hK, hb⟩ := L1_fp hPl hw hEu μ hμ hDN hβ t tc heq hL
  have hWfd : ∀ g, Wf g = WR (Pl.iP g) * Pw W g := fun g => by
    conv_lhs => rw [eq_iP_mul_finP g]
    rw [hWφ (Pl.iP g) (Pl.complexPlacesEmbedding_mem _) (finiteAdelicPart g).1 (finiteAdelicPart g).2, ← Pw_eq_Pw_finP hPl]
  set Φ' : UnitaryLift.AdelicOddUnitary E n → ℂ := fun g => ((‖t'.w g‖ : ℝ) : ℂ) * (Pw W g * fp wv τ g) with hΦ'
  have Φ'i : IntegrableOn Φ' DN μ := intOn_of (a := t'.w) (b := fp wv τ)
    ((Complex.continuous_ofReal.comp (continuous_norm.comp tc')).mul (Pc.mul fpc))
    (M := ENNReal.ofReal (C / ‖WR y0‖)) (fun g => by
      rw [enorm_mul, enorm_mul, enorm_ofReal_norm]
      calc _ ≤ ‖t'.w g‖ₑ * (ENNReal.ofReal (C / ‖WR y0‖) * ‖fp wv τ g‖ₑ) := by gcongr; exact Pb g
        _ = _ := by ring) (hb' τ) hK' ENNReal.ofReal_ne_top
  have t'ne : ∃ y ∈ ArchimedeanUnitarySubgroup E n, ((‖t'.w y‖ : ℝ) : ℂ) ≠ 0 := by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 ht'
    exact ⟨Pl.iP g, Pl.complexPlacesEmbedding_mem _, by rw [w_archimedeanPart]; simpa using hg⟩
  set F : ∀ v : V E, LocalOddUnitary n v → ℂ := fun v x => W v x * wv τ v x
  have H' := H Φ' (fun g => ((‖t'.w g‖ : ℝ) : ℂ)) F
    ((Complex.continuous_ofReal.comp (continuous_norm.comp tc')).comp continuous_subtype_val)
    (fun u hu hu' y hy => by simp only [heq' u hu hu' y, norm_mul, ψ.ps.nrm, one_mul]) hFc hFN hFs
    (fun y hy x hx => by
      show ((‖t'.w (y * x)‖ : ℝ) : ℂ) * (Pw W (y * x) * fp wv τ (y * x)) = _
      rw [tw_fin t' hx, Pw_mul_of_mem_Ginf hPl W hy, fp_inf hy, hPF])
  have Φi : IntegrableOn (fun g => t.w g * Wf g * fp wv τ g) DN μ := intOn_of (a := t.w) (b := fp wv τ)
    ((tc.mul hWc).mul fpc) (M := ENNReal.ofReal C) (fun g => by
      rw [enorm_mul, enorm_mul]
      calc _ ≤ ‖t.w g‖ₑ * ENNReal.ofReal C * ‖fp wv τ g‖ₑ := by
            gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hWb g)
        _ = _ := by ring) (hb τ) hK ENNReal.ofReal_ne_top
  by_cases hz : ∃ v, F v = 0
  · obtain ⟨v0, hv0⟩ := hz
    have hZ : OddUnitaryWhittakerIntegral (W v0) (wv τ v0) = 0 := by
      show doubleCosetIntegral _ _ (F v0) = 0
      rw [hv0]; exact quotientIntegral_zero _ _
    have hP0' : ∀ g, Pw W g * fp wv τ g = 0 := fun g => by
      rw [hPF]; exact fp_zero (fin_supp hPl hFs g) (congrFun hv0 (pV v0 g))
    have hZ' := hasProd_zero (f := fun v => OddUnitaryWhittakerIntegral (W v) (wv τ v)) hZ
    rw [hZ'.tprod_eq]
    refine ⟨⟨0, hZ'⟩, ?_, ?_⟩
    · rw [mul_zero]
      exact (integral_congr_ae (ae_of_all _ fun g => by
        show t.w g * Wf g * fp wv τ g = 0
        rw [hWfd, show t.w g * (WR (Pl.iP g) * Pw W g) * fp wv τ g =
          t.w g * WR (Pl.iP g) * (Pw W g * fp wv τ g) by ring, hP0', mul_zero])).trans (integral_zero _ _)
    · rw [mul_zero]
      exact (integral_congr_ae (ae_of_all _ fun g => by
        show Φ' g = 0
        simp only [hΦ', hP0', mul_zero])).trans (integral_zero _ _)
  push Not at hz
  obtain ⟨-, -, a', ha', e'⟩ := H'.1 Φ'i t'ne hz
  replace ha' : HasProd (fun v => OddUnitaryWhittakerIntegral (W v) (wv τ v)) a' := ha'
  rw [ha'.tprod_eq]
  refine ⟨⟨a', ha'⟩, ?_, e'⟩
  by_cases hf : ∃ y ∈ ArchimedeanUnitarySubgroup E n, WR y * t.w y ≠ 0
  · obtain ⟨-, -, a, ha, e⟩ := (H (fun g => t.w g * Wf g * fp wv τ g) (fun g => WR g * t.w g) F
      (by
        have : (fun y : ArchimedeanUnitarySubgroup E n => WR y.1 * t.w y.1) = fun y => Wf (y.1 * x0) / Pw W x0 * t.w y.1 :=
          funext fun y => by rw [hWReq y.1 y.2]
        rw [this]
        exact ((hWc.comp (continuous_subtype_val.mul continuous_const)).div_const _).mul
          (tc.comp continuous_subtype_val))
      (fun u hu hu' y hy => by
        rw [hWReq _ (mul_mem hu' hy), hWReq _ hy, mul_assoc, hWN u hu, heq u hu hu' y]
        have : ψ.χ (UnitaryLift.whittakerArgument u) ≠ 0 := ψ.ps.ne _
        field_simp)
      hFc hFN hFs (fun y hy x hx => by
        rw [tw_fin t hx, hWφ y hy x hx, fp_inf hy, ← hPF]; ring)).1 Φi hf hz
    rw [e, ha.unique ha']
  · push Not at hf
    have e0 : ∀ g, t.w g * Wf g * fp wv τ g = 0 := fun g => by
      rw [hWfd, ← w_archimedeanPart t g, show t.w (Pl.iP g) * (WR (Pl.iP g) * Pw W g) * fp wv τ g =
        (WR (Pl.iP g) * t.w (Pl.iP g)) * (Pw W g * fp wv τ g) by ring, hf (Pl.iP g) (Pl.complexPlacesEmbedding_mem _), zero_mul]
    rw [integral_congr_ae (ae_of_all _ e0), integral_zero,
      integral_congr_ae (ae_of_all _ fun y : ArchimedeanUnitarySubgroup E n => by
        show ((β y : ℝ) : ℂ) * (WR y.1 * t.w y.1) = 0
        rw [hf y.1 y.2, mul_zero]), integral_zero, mul_zero, zero_mul]
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
  {wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ} {σ0 : Sigma0 ψ n κ}
variable (hPl : PlaceDecomposition ψ n) (hw : IsLocalFunctionFamily ψ wv)
include hPl hw
theorem fp_mul_localGroupEmbeddingHom (τ : ℝ) (g : UnitaryLift.AdelicOddUnitary E n) (v : V E) (x : LocalOddUnitary n v) :
    fp wv τ (g * Pl.localGroupEmbeddingHom v x) = wv τ v (pV v g * x) * ∏ᶠ (v' : V E) (_ : v' ≠ v), wv τ v' (pV v' g) := by
  obtain ⟨-, -, -, -, hsupp, -⟩ := stFp E n ψ wv hPl hw
  rw [fp, ← mul_finprod_cond_ne v (hsupp τ (g * Pl.localGroupEmbeddingHom v x)), map_mul, Pl.pV_localGroupEmbeddingHom]
  congr 1
  refine finprod_congr fun v' => finprod_congr fun hv => ?_
  rw [map_mul, Pl.pV_localGroupEmbeddingHom_of_ne hv, mul_one]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem integral_mul_wI_translate_eq (t : ArchimedeanTestVectors σ0) {h : ℝ → ℂ} (hh : Integrable h) {v : V E} {m0 : LocalOddUnitary n v → ℂ} (hm0 : IsLocallyConstant m0)
    (hs : HasCompactSupport m0) (hrep : ∀ τ g, ∫ x, m0 x * wv τ v (g * x) ∂haarAny _ = wv τ v g)
    (g : UnitaryLift.AdelicOddUnitary E n) : ∫ x, m0 x * t.wI wv h (g * Pl.localGroupEmbeddingHom v x) ∂haarAny _ = t.wI wv h g := by
  obtain ⟨-, hfpc, -, -, hsupp, -, hK, -⟩ := stFp E n ψ wv hPl hw
  have m0c := hm0.continuous
  obtain ⟨C, hC⟩ := hK _ (hs.isCompact.image ((continuous_const_mul g).comp (Pl.jVh_cont v)))
  have hb : ∀ x τ, ‖m0 x * (h τ * fp wv τ (g * Pl.localGroupEmbeddingHom v x))‖ ≤ ‖m0 x‖ * ‖h τ‖ * C := fun x τ => by
    by_cases hx : x ∈ tsupport m0
    · rw [norm_mul, norm_mul, mul_assoc]
      gcongr
      exact hC τ _ ⟨x, hx, rfl⟩
    · rw [image_eq_zero_of_notMem_tsupport hx]; simp
  have hi : Integrable (fun p : LocalOddUnitary n v × ℝ => m0 p.1 * (h p.2 * fp wv p.2 (g * Pl.localGroupEmbeddingHom v p.1)))
      ((haarAny (LocalOddUnitary n v)).prod volume) := by
    have hm0i : Integrable m0 (haarAny (LocalOddUnitary n v)) := m0c.integrable_of_hasCompactSupport hs
    refine Integrable.mono' ((hm0i.norm.mul_prod hh.norm).mul_const C) ?_ (ae_of_all _ fun p => hb p.1 p.2)
    exact (m0c.comp continuous_fst).aestronglyMeasurable.mul
      ((hh.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
        (hfpc.comp (continuous_snd.prodMk ((continuous_const_mul g).comp
          ((Pl.jVh_cont v).comp continuous_fst)))).aestronglyMeasurable)
  have tj : ∀ x, t.w (g * Pl.localGroupEmbeddingHom v x) = t.w g := fun x => by
    simp only [ArchimedeanTestVectors.w, map_mul, Pl.pC_localGroupEmbeddingHom, mul_one]
  have e1 : ∀ x, m0 x * t.wI wv h (g * Pl.localGroupEmbeddingHom v x) = t.w g * ∫ τ, m0 x * (h τ * fp wv τ (g * Pl.localGroupEmbeddingHom v x)) :=
    fun x => by rw [wI_eq_w_mul_uI, tj, uI, integral_const_mul]; ring
  have e2 : ∀ τ, ∫ x, m0 x * (h τ * fp wv τ (g * Pl.localGroupEmbeddingHom v x)) ∂haarAny _ = h τ * fp wv τ g := fun τ => by
    have e3 : fp wv τ g = wv τ v (pV v g) * ∏ᶠ (v' : V E) (_ : v' ≠ v), wv τ v' (pV v' g) := by
      simpa using fp_mul_localGroupEmbeddingHom hPl hw τ g v 1
    simp only [fp_mul_localGroupEmbeddingHom hPl hw τ g v]
    rw [e3, ← hrep τ (pV v g), ← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  simp only [e1]
  rw [integral_const_mul, integral_integral_swap (f := fun x τ => m0 x * (h τ * fp wv τ (g * Pl.localGroupEmbeddingHom v x))) hi,
    wI_eq_w_mul_uI, uI]
  simp only [e2]
set_option synthInstance.maxHeartbeats 400000 in
theorem integral_family_fubini (hEu : EulerG E n) (μ : Measure (UnitaryLift.AdelicOddUnitary E n)) (hμ : μ.IsHaarMeasure) {DN : Set (UnitaryLift.AdelicOddUnitary E n)}
    (hDN : IsSubgroupFundamentalDomain (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) DN μ) {β : ArchimedeanUnitarySubgroup E n → NNReal} (hβ : IsArchimedeanBruhatFunction β) (t : ArchimedeanTestVectors σ0)
    (tc : Continuous t.w) (heq : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g)
    (hL : ∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖t.w y.1‖ₑ ∂haarAny _ < ⊤) {h : ℝ → ℂ} (hh : Integrable h)
    {Wf : UnitaryLift.AdelicOddUnitary E n → ℂ} (hWc : Continuous Wf) {C : ℝ} (hWb : ∀ g, ‖Wf g‖ ≤ C) :
    ∫ g in DN, t.wI wv h g * Wf g ∂μ = ∫ τ, h τ * ∫ g in DN, t.w g * Wf g * fp wv τ g ∂μ := by
  obtain ⟨K, hK, hb, -⟩ := L1_joint hPl hw hEu μ hμ hDN hβ t tc heq hL hh
  obtain ⟨-, hfpc, -⟩ := stFp E n ψ wv hPl hw
  have := hμ
  have : SigmaFinite μ := inferInstance
  have : SigmaFinite (μ.restrict DN) := Restrict.sigmaFinite μ DN
  have hm : AEStronglyMeasurable (fun p : UnitaryLift.AdelicOddUnitary E n × ℝ => h p.2 * (t.w p.1 * Wf p.1 * fp wv p.2 p.1))
      ((μ.restrict DN).prod volume) :=
    (hh.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (((tc.comp continuous_fst).mul (hWc.comp continuous_fst)).mul (hfpc.comp continuous_swap)).aestronglyMeasurable
  have hi : Integrable (fun p : UnitaryLift.AdelicOddUnitary E n × ℝ => h p.2 * (t.w p.1 * Wf p.1 * fp wv p.2 p.1))
      ((μ.restrict DN).prod volume) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm]
    calc _ ≤ ∫⁻ g in DN, ENNReal.ofReal C * (∫⁻ τ, ‖h τ‖ₑ * (‖t.w g‖ₑ * ‖fp wv τ g‖ₑ)) ∂μ := by
          refine lintegral_mono fun g => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun τ => ?_
          simp only [enorm_mul]
          have : ‖Wf g‖ₑ ≤ ENNReal.ofReal C := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hWb g)
          calc _ ≤ ‖h τ‖ₑ * (‖t.w g‖ₑ * ENNReal.ofReal C * ‖fp wv τ g‖ₑ) := by gcongr
            _ = _ := by ring
      _ ≤ ENNReal.ofReal C * K := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top
  have e : ∀ g, t.wI wv h g * Wf g = ∫ τ, h τ * (t.w g * Wf g * fp wv τ g) := fun g => by
    rw [wI_eq_w_mul_uI, uI, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun τ => by ring)
  simp only [e]
  rw [integral_integral_swap (f := fun g τ => h τ * (t.w g * Wf g * fp wv τ g)) hi]
  exact integral_congr_ae (ae_of_all _ fun τ => integral_const_mul _ _)
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
  {σ0 : Sigma0 ψ n κ} {wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ}
set_option synthInstance.maxHeartbeats 400000 in
theorem euler_step (hPl : PlaceDecomposition ψ n) (hw : IsLocalFunctionFamily ψ wv) (hEu : EulerG E n) {μ : Measure (UnitaryLift.AdelicOddUnitary E n)}
    (hμ : μ.IsHaarMeasure) {DN : Set (UnitaryLift.AdelicOddUnitary E n)} (hDN : IsSubgroupFundamentalDomain (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) DN μ)
    {β : ArchimedeanUnitarySubgroup E n → NNReal} (hβ : IsArchimedeanBruhatFunction β) {c : ℝ} (hc : 0 < c) (H : EulerFactorisationWith μ DN β c)
    (t t' : ArchimedeanTestVectors σ0) (tc : Continuous t.w) (tc' : Continuous t'.w)
    (heq : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g)
    (heq' : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t'.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t'.w g)
    (hL : ∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖t.w y.1‖ₑ ∂haarAny _ < ⊤) (hL' : ∫⁻ y : ArchimedeanUnitarySubgroup E n, β y * ‖t'.w y.1‖ₑ ∂haarAny _ < ⊤)
    (ht' : t'.w ≠ 0) {h : ℝ → ℂ} (hh : Integrable h)
    {Wf WR : UnitaryLift.AdelicOddUnitary E n → ℂ} {W : ∀ v : V E, LocalOddUnitary n v → ℂ} (hWc : Continuous Wf) {C : ℝ}
    (hWb : ∀ g, ‖Wf g‖ ≤ C) (hWN : ∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g, Wf (u * g) = (ψ.χ (UnitaryLift.whittakerArgument u))⁻¹ * Wf g)
    (hWφ : ∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ x ∈ FiniteAdelicSubgroup E n, Wf (g * x) = WR g * ∏ᶠ v, W v (pV v x)) (hne : Wf ≠ 0)
    (hW : ∀ v, FSmooth (W v) ∧ IsUnitaryWhittakerFunction (ψ.at v) (W v) ∧ ∃ C, ∀ g, ‖W v g‖ ≤ C) (hsph : ∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary (W v)) :
    (∀ τ, Multipliable fun v => OddUnitaryWhittakerIntegral (W v) (wv τ v)) ∧ (Integrable fun τ => h τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (wv τ v)) ∧
      ∫ g in DN, t.wI wv h g * Wf g ∂μ =
        c * (∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * (WR y.1 * t.w y.1) ∂haarAny _) * ∫ τ, h τ * ∏' v, OddUnitaryWhittakerIntegral (W v) (wv τ v) := by
  have ET := fun τ => euler_tau (wv := wv) hPl hw hEu hμ hDN hβ H t t' tc tc' heq heq' hL hL' ht' hWc hWb hWN hWφ hne
    hW hsph τ
  refine ⟨fun τ => (ET τ).1, ?_, ?_⟩
  · obtain ⟨y0, hy0, x0, hx0, hWR0, hP0, hWReq, hPeq⟩ := fac_data hPl (W := W) hWφ hne
    have Pc : Continuous (Pw W) := by
      have : Pw W = fun g => Wf (y0 * (finiteAdelicPart g).1) / WR y0 := funext hPeq
      rw [this]; exact (hWc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_finiteAdelicPart))).div_const _
    have Pb : ∀ g, ‖Pw W g‖ₑ ≤ ENNReal.ofReal (C / ‖WR y0‖) := fun g => by
      rw [← ofReal_norm, hPeq, norm_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hWb _) (norm_nonneg _))
    obtain ⟨K', hK', hb'⟩ := L1_fp hPl hw hEu μ hμ hDN hβ t' tc' heq' hL'
    obtain ⟨-, hfpc, -⟩ := stFp E n ψ wv hPl hw
    have := hμ
    have : SigmaFinite μ := inferInstance
    have : SigmaFinite (μ.restrict DN) := Restrict.sigmaFinite μ DN
    set I' : ℂ := ∫ y : ArchimedeanUnitarySubgroup E n, ((β y : ℝ) : ℂ) * ((‖t'.w y.1‖ : ℝ) : ℂ) ∂haarAny _ with hI'd
    have hI' : I' ≠ 0 := by
      obtain ⟨g, hg⟩ := Function.ne_iff.1 ht'
      have hpos := stPos E n β hβ t'.w tc' (fun u hu hu' y hy => by rw [heq' u hu hu' y, norm_mul, ψ.ps.nrm, one_mul])
        ⟨Pl.iP g, Pl.complexPlacesEmbedding_mem _, by rw [w_archimedeanPart]; exact hg⟩
      have e : I' = ((∫ y : ArchimedeanUnitarySubgroup E n, (β y : ℝ) * ‖t'.w y.1‖ ∂haarAny _ : ℝ) : ℂ) := by
        rw [hI'd, ← integral_complex_ofReal]
        exact integral_congr_ae (ae_of_all _ fun y => by push_cast; ring)
      rw [e, Complex.ofReal_ne_zero, integral_eq_lintegral_of_nonneg_ae (f := fun y : ArchimedeanUnitarySubgroup E n => (β y : ℝ) * ‖t'.w y.1‖)
        (ae_of_all _ fun y => mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
        ((NNReal.continuous_coe.comp hβ.1).mul (continuous_norm.comp (tc'.comp continuous_subtype_val))).aestronglyMeasurable]
      refine ENNReal.toReal_ne_zero.2 ⟨?_, ?_⟩
      · refine fun h0 => hpos ?_
        rw [← h0]; refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal, ofReal_norm]
      · refine ne_top_of_le_ne_top hL'.ne (le_of_eq (lintegral_congr fun y => ?_))
        rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal, ofReal_norm]
    have hc0 : (c : ℂ) * I' ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') hI'
    set Φi : ℝ → ℂ := fun τ => ∫ g in DN, ((‖t'.w g‖ : ℝ) : ℂ) * (Pw W g * fp wv τ g) ∂μ with hΦid
    have eP : ∀ τ, ∏' v, OddUnitaryWhittakerIntegral (W v) (wv τ v) = ((c : ℂ) * I')⁻¹ * Φi τ := fun τ => by
      have e2 := (ET τ).2.2
      rw [show Φi τ = ∫ g in DN, ((‖t'.w g‖ : ℝ) : ℂ) * (Pw W g * fp wv τ g) ∂μ from rfl, e2, ← mul_assoc,
        inv_mul_cancel₀ hc0, one_mul]
    simp only [eP]
    have hjc : Continuous fun p : ℝ × UnitaryLift.AdelicOddUnitary E n => ((‖t'.w p.2‖ : ℝ) : ℂ) * (Pw W p.2 * fp wv p.1 p.2) :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp (tc'.comp continuous_snd))).mul
        ((Pc.comp continuous_snd).mul hfpc)
    have hm : AEStronglyMeasurable Φi volume :=
      (hjc.aestronglyMeasurable (μ := volume.prod (μ.restrict DN))).integral_prod_right'
    refine hh.mul_bdd (hm.const_mul _) (c := ‖((c : ℂ) * I')⁻¹‖ * (ENNReal.ofReal (C / ‖WR y0‖) * K').toReal)
      (ae_of_all _ fun τ => ?_)
    rw [norm_mul]
    gcongr
    rw [← toReal_enorm]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK') ?_
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc _ ≤ ∫⁻ g in DN, ENNReal.ofReal (C / ‖WR y0‖) * (‖t'.w g‖ₑ * ‖fp wv τ g‖ₑ) ∂μ := lintegral_mono fun g => by
          rw [enorm_mul, enorm_mul, enorm_ofReal_norm]
          calc _ ≤ ‖t'.w g‖ₑ * (ENNReal.ofReal (C / ‖WR y0‖) * ‖fp wv τ g‖ₑ) := by gcongr; exact Pb g
            _ = _ := by ring
      _ ≤ _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr; exact hb' τ
  · rw [integral_family_fubini hPl hw hEu μ hμ hDN hβ t tc heq hL hh hWc hWb, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun τ => by beta_reduce; rw [(ET τ).2.1]; ring)
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.FundamentalDomainUnfolding
open SymplecticTransfer UnitaryLift UnitaryWhittaker
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open Function (mulSupport)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
  {m : UnitaryLift.BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ}
set_option synthInstance.maxHeartbeats 400000 in
theorem avg_step (hPl : PlaceDecomposition ψ n) {wv : ℝ → ∀ v : V E, LocalOddUnitary n v → ℂ} (hw : IsLocalFunctionFamily ψ wv) (hM : StMeas (unitaryDatumG E n))
    {DN : Set (UnitaryLift.AdelicOddUnitary E n)} (hDN : IsSubgroupFundamentalDomain (ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E)) DN m.μ) (hDNm : MeasurableSet DN)
    (t : ArchimedeanTestVectors σ0) (heq : ∀ ν ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ν ∈ ArchimedeanUnitarySubgroup E n → ∀ g, t.w (ν * g) = ψ.χ (UnitaryLift.whittakerArgument ν) * t.w g)
    (h : ℝ → ℂ) (Rp : Set (GG n E)) (hRp : IsUnipotentCosetTransversal Rp) (wIc : Continuous (t.wI wv h))
    (wNF : ∀ δ ∈ ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g, t.wI wv h (δ * g) = t.wI wv h g) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hwL : ∫⁻ g in DN, ‖t.wI wv h g‖ₑ ∂m.μ ≤ K) {φ : UnitaryLift.AdelicOddUnitary E n → ℂ} (φc : Continuous φ)
    (φΓ : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) {Cφ : ℝ} (hCφ : ∀ g, ‖φ g‖ ≤ Cφ) :
    ∫ g in m.D, (∑' γ : Rp, t.wI wv h (rationalPointsToAdelic₂ γ.1 * g)) * φ g ∂m.μ = ∫ g in DN, t.wI wv h g * Wφ ψ m φ g ∂m.μ := by
  have hμ := m.haar
  have : SigmaFinite m.μ := inferInstance
  have := m.q.1
  haveI hνR : m.ν.IsMulRightInvariant := (hM.2.2.2.2 (unitaryDatumG E n).wt (unitaryDatumG E n).neg (fun i j h => h)).2 m.ν m.q.1
  haveI : m.ν.IsInvInvariant := haar_inv_of_right m.ν
  have Wc : Continuous (Wφ ψ m φ) := UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.W_cont φc hCφ
  have WN : ∀ u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g, Wφ ψ m φ (u * g) = (ψ.χ (UnitaryLift.whittakerArgument u))⁻¹ * Wφ ψ m φ g :=
    fun u hu g => UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.W_left φΓ hu g
  have wφi : IntegrableOn (fun g => t.wI wv h g * φ g) DN m.μ := by
    refine ⟨(wIc.mul φc).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc _ ≤ ∫⁻ g in DN, ENNReal.ofReal Cφ * ‖t.wI wv h g‖ₑ ∂m.μ := lintegral_mono fun g => by
          rw [enorm_mul, mul_comm]; gcongr; rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hCφ g)
      _ ≤ ENNReal.ofReal Cφ * K := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top
  have hU1 := unfold (UnitaryConverseTheorem.UnfoldingRepresentatives.repsOf hRp) m.fd hDN hDNm wφi wNF φΓ
  have hU2 := (stAvg : StAvg) m.q.2.1 m.q.2.2.1 hDN hDNm wIc.measurable φc.measurable hCφ
    ((UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.chi_cont (ψ := ψ)).comp continuous_subtype_val).measurable (fun x => ψ.ps.nrm _)
    (fun x g => wI_unipotent_mul hPl hw t heq h x.2 g) (fun x hx => UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.chi_rat hx) φΓ (hwL.trans_lt hK.lt_top).ne
  exact hU1.trans hU2
set_option synthInstance.maxHeartbeats 400000 in
theorem core (hB : Base) (hU : Unr E) (hn : 1 ≤ n) (hG : Glob ψ m) (h34 : RealPlaceWhittakerVectorBound m σ0 0) : UnfoldingIdentity m σ0 := by
  obtain ⟨hPl, -, -, hSmV, -, -, -, hEu, -, hEx, -⟩ := hG
  intro β hβ
  have hμ := m.haar
  have hM : StMeas (unitaryDatumG E n) := hB.2.2.2.1 E (UnitaryLift.OddUnitaryIndex n) (OddFormMatrix n (AdeleRingProduct E)) (unitaryDatumG E n) hU
  have hΓeq : ΓG E n = ΓU (OddFormMatrix n (AdeleRingProduct E)) := hPl.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨DN0, hDN0⟩ := hEx.1 m.μ m.haar
  obtain ⟨DN, hDNm, hDN⟩ := fd_meas hDN0
  obtain ⟨c, hc, H⟩ := hEu m.μ DN β m.haar hDN hβ.1 hβ.2
  refine ⟨c, hc, fun t wv h Rp hw hh hRp => ?_⟩
  obtain ⟨⟨t', ht'⟩, H34⟩ := h34
  obtain ⟨hWR, heq, hL, hR, -⟩ := H34 t
  obtain ⟨hWR', heq', hL', -, -⟩ := H34 t'
  have tc := hWR.cont
  have tc' := hWR'.cont
  have wIc : Continuous (t.wI wv h) := tc.mul (continuous_uI hPl hw h)
  have wNF : ∀ δ ∈ ΓG E n ⊓ OddUnitaryBorelRadical n (AdeleRingProduct E), ∀ g, t.wI wv h (δ * g) = t.wI wv h g :=
    fun δ hδ g => wI_rational_unipotent_mul hPl hw t heq h hδ g
  obtain ⟨K, hK, -, hwL⟩ := L1_joint hPl hw hEu m.μ m.haar hDN hβ t tc heq (hL β hβ) hh
  obtain ⟨J, hJo, hJ⟩ := exists_open_subgroup_uI_mul_eq hPl hw
  obtain ⟨α, hαT, hα⟩ := hR J hJo
  have hαw : LocalHarmonicAnalysis.CuspFormDecay.cv m.μ α (t.wI wv h) = t.wI wv h := hα (uI wv h) (continuous_uI hPl hw h)
    (fun g y hy => uI_mul_of_mem_Ginf hPl hw h g hy) (fun g j hj => hJ h g j hj)
  obtain ⟨αc, αs⟩ := stTest E _ _ α hαT
  obtain ⟨hsum, Ac, AΓ, Aα, LocalExponentialFactor, Am0⟩ := stConv E n ψ hB hU hn hPl m.μ m.haar DN hDN hDNm Rp hRp (t.wI wv h) α
    wIc wNF (hwL.trans_lt hK.lt_top).ne αc αs hαw
  set A : UnitaryLift.AdelicOddUnitary E n → ℂ := fun g => ∑' γ : Rp, t.wI wv h (rationalPointsToAdelic₂ γ.1 * g) with hAd
  obtain ⟨hpt, hfpc, -⟩ := stFp E n ψ wv hPl hw
  refine ⟨fun g => ⟨?_, hsum g⟩, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hpt g
    exact hh.mul_bdd (hfpc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun τ => hC τ)
  · obtain ⟨v, m0, hm0, hs, hrep, hcusp⟩ := hw.cusp
    have Acu : Cuspidal (ΓG E n) (𝒩G E n) A := stCuspM E n hn hU v m0 hm0 hs hcusp A Ac AΓ
      (Am0 v m0 hm0.continuous hs fun g => integral_mul_wI_translate_eq hPl hw t hh hm0 hs hrep g)
    obtain ⟨C, hC⟩ := stBdd E n ψ hB hU hn hPl m.μ m.haar A α ⟨Ac, fun γ hγ g => AΓ γ (hΓeq ▸ hγ) g⟩ Acu
      hαT Aα LocalExponentialFactor
    have hD : m.μ m.D < ⊤ := (hM.2.2.2.1 m.μ m.haar).2.2 m.D (hΓeq ▸ m.fd)
    have : IsFiniteMeasure (m.μ.restrict m.D) := ⟨by simpa using hD⟩
    exact ⟨Ac, AΓ, MemLp.of_bound Ac.aestronglyMeasurable C (ae_of_all _ hC), Acu⟩
  intro σ φ hσ hφ
  obtain ⟨φc, φΓ, -, -⟩ := hσ.1.1 hφ.1
  obtain ⟨Cφ, hCφ⟩ := ((hSmV σ hσ).1 φ φ 0 1 hφ hφ).2.2.2.2.1
  have hU := avg_step hPl hw hM hDN hDNm t heq h Rp hRp wIc wNF hK hwL φc φΓ hCφ
  refine ⟨fun hW0 => hU.trans (by rw [hW0]; simp), fun WR W hWloc hsph hfac hne => ?_⟩
  have := m.q.1
  haveI : m.ν.IsMulRightInvariant := (hM.2.2.2.2 (unitaryDatumG E n).wt (unitaryDatumG E n).neg (fun i j h => h)).2 m.ν m.q.1
  obtain ⟨h1, h2, h3⟩ := euler_step hPl hw hEu m.haar hDN hβ hc H t t' tc tc' heq heq' (hL β hβ) (hL' β hβ) ht' hh
    (UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.W_cont φc hCφ) (fun g => UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.W_le hCφ) (fun u hu g => UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics.W_left φΓ hu g) hfac hne hWloc hsph
  exact ⟨h1, h2, hU.trans h3⟩
end UnitaryConverseTheorem.FundamentalDomainUnfolding
end
end
section
namespace UnitaryConverseTheorem
theorem t35 : UnitaryWhittaker.UnfoldingIdentityOfBound := fun hB _ _ _ _ _ _ _ _ _ _ _ _ hU hn hG _ h34 => FundamentalDomainUnfolding.core hB hU hn hG h34
end UnitaryConverseTheorem
end
