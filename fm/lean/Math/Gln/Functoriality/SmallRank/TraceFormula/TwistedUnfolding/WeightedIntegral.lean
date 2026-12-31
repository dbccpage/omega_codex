import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.ParabolicSupport
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Duality
import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.PolygonInvariance
section
open MeasureTheory ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
variable {X Y H : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace H] {μ : Measure X} {μ' : Measure Y}
  {a : X → ℝ} {b : Y → ℝ} {β : X → H} {ι : Y → H} {Rl : H → H → Prop} {C₀ : ℝ}
def LintegralUnfolding (μ : Measure X) (μ' : Measure Y) (a : X → ℝ) (b : Y → ℝ) (β : X → H) (ι : Y → H) (Rl : H → H → Prop) (C₀ : ℝ) : Prop :=
  ∀ f : H → ℝ≥0∞, Measurable f → (∀ x y, Rl x y → f x = f y) →
    ∫⁻ m, ENNReal.ofReal (a m) * f (β m) ∂μ = ENNReal.ofReal C₀ * ∫⁻ y, ENNReal.ofReal (b y) * f (ι y) ∂μ'
theorem real_int (hU : LintegralUnfolding μ μ' a b β ι Rl C₀) (hC : 0 < C₀) (ha : Measurable a) (ha0 : ∀ m, 0 ≤ a m) (hb : Measurable b) (hb0 : ∀ y, 0 ≤ b y)
    (hβ : Measurable β) (hι : Measurable ι) {u : H → ℝ} (hu : Measurable u) (hi : ∀ x y, Rl x y → u x = u y)
    (hfin : ∫⁻ y, ENNReal.ofReal (b y) * ‖u (ι y)‖ₑ ∂μ' ≠ ⊤) :
    Integrable (fun m => a m * u (β m)) μ ∧ Integrable (fun y => b y * u (ι y)) μ' ∧
      ∫ m, a m * u (β m) ∂μ = C₀ * ∫ y, b y * u (ι y) ∂μ' := by
  have hn : ∀ (c r : ℝ), 0 ≤ c → ‖c * r‖ₑ = ENNReal.ofReal c * ‖r‖ₑ := fun c r h => by
    rw [enorm_mul, Real.enorm_of_nonneg h]
  have i1 : Integrable (fun m => a m * u (β m)) μ := by
    refine ⟨(ha.mul (hu.comp hβ)).aestronglyMeasurable, ?_⟩
    show ∫⁻ m, ‖a m * u (β m)‖ₑ ∂μ < ⊤
    simp_rw [fun m => hn (a m) (u (β m)) (ha0 m)]
    have := hU (fun x => ‖u x‖ₑ) hu.enorm fun x y h => by simp only [hi x y h]
    rw [this]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top
  have i2 : Integrable (fun y => b y * u (ι y)) μ' := by
    refine ⟨(hb.mul (hu.comp hι)).aestronglyMeasurable, ?_⟩
    show ∫⁻ m, ‖b m * u (ι m)‖ₑ ∂μ' < ⊤
    simp_rw [fun m => hn (b m) (u (ι m)) (hb0 m)]
    exact hfin.lt_top
  refine ⟨i1, i2, ?_⟩
  have hp : ∀ (c r : ℝ), 0 ≤ c → ENNReal.ofReal (c * r) = ENNReal.ofReal c * ENNReal.ofReal r := fun c r h => ENNReal.ofReal_mul h
  have hq : ∀ (c r : ℝ), 0 ≤ c → ENNReal.ofReal (-(c * r)) = ENNReal.ofReal c * ENNReal.ofReal (-r) := fun c r h => by
    rw [← mul_neg]; exact ENNReal.ofReal_mul h
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part i2]
  simp_rw [fun m => hp (a m) (u (β m)) (ha0 m), fun m => hq (a m) (u (β m)) (ha0 m), fun y => hp (b y) (u (ι y)) (hb0 y),
    fun y => hq (b y) (u (ι y)) (hb0 y)]
  have e1 := hU (fun x => ENNReal.ofReal (u x)) hu.ennreal_ofReal fun x y h => by simp only [hi x y h]
  have e2 := hU (fun x => ENNReal.ofReal (-u x)) hu.neg.ennreal_ofReal fun x y h => by simp only [hi x y h]
  rw [e1, e2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, mul_sub]
theorem cplx_int (hU : LintegralUnfolding μ μ' a b β ι Rl C₀) (hC : 0 < C₀) (ha : Measurable a) (ha0 : ∀ m, 0 ≤ a m) (hb : Measurable b) (hb0 : ∀ y, 0 ≤ b y)
    (hβ : Measurable β) (hι : Measurable ι) {f : H → ℂ} (hf : Measurable f) (hi : ∀ x y, Rl x y → f x = f y)
    (hfin : ∫⁻ y, ENNReal.ofReal (b y) * ‖f (ι y)‖ₑ ∂μ' ≠ ⊤) :
    Integrable (fun m => (a m : ℂ) * f (β m)) μ ∧
      ∫ m, (a m : ℂ) * f (β m) ∂μ = (C₀ : ℂ) * ∫ y, (b y : ℂ) * f (ι y) ∂μ' := by
  have hle : ∀ (g : ℂ → ℝ), (∀ z, ‖g z‖ₑ ≤ ‖z‖ₑ) → ∫⁻ y, ENNReal.ofReal (b y) * ‖g (f (ι y))‖ₑ ∂μ' ≠ ⊤ := fun g hg =>
    ne_top_of_le_ne_top hfin (lintegral_mono fun y => mul_le_mul_right (hg _) _)
  have re := real_int hU hC ha ha0 hb hb0 hβ hι (u := fun x => (f x).re) (Complex.measurable_re.comp hf)
    (fun x y h => by simp only [hi x y h]) (hle Complex.re fun z => by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (Complex.abs_re_le_norm z))
  have im := real_int hU hC ha ha0 hb hb0 hβ hι (u := fun x => (f x).im) (Complex.measurable_im.comp hf)
    (fun x y h => by simp only [hi x y h]) (hle Complex.im fun z => by
      rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm z))
  obtain ⟨r1, r2, r3⟩ := re
  obtain ⟨m1, m2, m3⟩ := im
  have e : ∀ {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} {c : Z → ℝ} {g : Z → ℂ}, Integrable (fun z => c z * (g z).re) ρ →
      Integrable (fun z => c z * (g z).im) ρ → Integrable (fun z => (c z : ℂ) * g z) ρ ∧
      ∫ z, (c z : ℂ) * g z ∂ρ = ((∫ z, c z * (g z).re ∂ρ : ℝ) : ℂ) + ((∫ z, c z * (g z).im ∂ρ : ℝ) : ℂ) * Complex.I := by
    intro Z _ ρ c g p q
    have s : ∀ z, (c z : ℂ) * g z = ((c z * (g z).re : ℝ) : ℂ) + ((c z * (g z).im : ℝ) : ℂ) * Complex.I := fun z => by
      conv_lhs => rw [← Complex.re_add_im (g z)]
      push_cast; ring
    have p' : Integrable (fun z => ((c z * (g z).re : ℝ) : ℂ)) ρ := p.ofReal
    have q' : Integrable (fun z => ((c z * (g z).im : ℝ) : ℂ) * Complex.I) ρ := (q.ofReal (𝕜 := ℂ)).mul_const Complex.I
    simp_rw [s]
    refine ⟨p'.add q', ?_⟩
    rw [integral_add p' q', integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
  obtain ⟨A1, A2⟩ := e r1 m1
  obtain ⟨B1, B2⟩ := e r2 m2
  refine ⟨A1, ?_⟩
  rw [A2, B2, r3, m3]
  push_cast; ring
theorem int_bound (hU : LintegralUnfolding μ μ' a b β ι Rl C₀) (hC : 0 < C₀) (ha : Measurable a) (ha0 : ∀ m, 0 ≤ a m) (hb : Measurable b) (hb0 : ∀ y, 0 ≤ b y)
    (hβ : Measurable β) (hι : Measurable ι) {f : H → ℂ} (hf : Measurable f) (hi : ∀ x y, Rl x y → f x = f y)
    (hfin : ∫⁻ y, ENNReal.ofReal (b y) * ‖f (ι y)‖ₑ ∂μ' ≠ ⊤) {D : X → ℂ} (hD : Measurable D) (c₁ : ℂ) {W : H → ℝ≥0∞} (hW : Measurable W)
    (hWi : ∀ x y, Rl x y → W x = W y) (hpw : ∀ m, ‖D m - c₁ * f (β m)‖ₑ ≤ W (β m)) {ε : ℝ≥0∞}
    (hε : ∫⁻ y, ENNReal.ofReal (b y) * W (ι y) ∂μ' ≤ ε) (hεt : ε ≠ ⊤) :
    ‖(∫ m, (a m : ℂ) * D m ∂μ) - c₁ * (C₀ * ∫ y, (b y : ℂ) * f (ι y) ∂μ')‖ₑ ≤ ENNReal.ofReal C₀ * ε := by
  obtain ⟨i1, i2⟩ := cplx_int hU hC ha ha0 hb hb0 hβ hι hf hi hfin
  have hm : Measurable fun m => (a m : ℂ) * (D m - c₁ * f (β m)) :=
    (Complex.measurable_ofReal.comp ha).mul (hD.sub (measurable_const.mul (hf.comp hβ)))
  have hL : ∫⁻ m, ‖(a m : ℂ) * (D m - c₁ * f (β m))‖ₑ ∂μ ≤ ENNReal.ofReal C₀ * ε := by
    calc ∫⁻ m, ‖(a m : ℂ) * (D m - c₁ * f (β m))‖ₑ ∂μ ≤ ∫⁻ m, ENNReal.ofReal (a m) * W (β m) ∂μ := by
          refine lintegral_mono fun m => ?_
          have e0 : ‖(a m : ℂ)‖ₑ = ENNReal.ofReal (a m) := by
            rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (ha0 m)]
          rw [enorm_mul, e0]
          exact mul_le_mul_right (hpw m) _
      _ = ENNReal.ofReal C₀ * ∫⁻ y, ENNReal.ofReal (b y) * W (ι y) ∂μ' := hU W hW hWi
      _ ≤ _ := mul_le_mul_right hε _
  have hG : Integrable (fun m => (a m : ℂ) * (D m - c₁ * f (β m))) μ :=
    ⟨hm.aestronglyMeasurable, lt_of_le_of_lt hL (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hεt.lt_top)⟩
  have e : ∀ m, (a m : ℂ) * D m = (a m : ℂ) * (D m - c₁ * f (β m)) + c₁ * ((a m : ℂ) * f (β m)) := fun m => by ring
  simp_rw [e]
  rw [integral_add hG (i1.const_mul c₁), integral_const_mul, i2, add_sub_cancel_right]
  exact (enorm_integral_le_lintegral_enorm _).trans hL
end WeightedUnfolding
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
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ} {i : ℕ}
  {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {t : ProductTestFunction₄ E N}
theorem isClosed_NA : IsClosed ((AdelicUnipotentRadical₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) := by
  have e : ((AdelicUnipotentRadical₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) = ((AdelicParabolic₃ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) ∩
      ((⋂ (w : AutomorphicRepresentationsGL.RP E) (a : Fin N) (b : Fin N) (_ : bk I a = bk I b), {x : AdelicGeneralLinear E N | (x.1.1 w).val a b = if a = b then 1 else 0}) ∩
      (⋂ (w : AutomorphicRepresentationsGL.CP E) (a : Fin N) (b : Fin N) (_ : bk I a = bk I b), {x : AdelicGeneralLinear E N | (x.1.2 w).val a b = if a = b then 1 else 0}) ∩
      (⋂ (a : Fin N) (b : Fin N) (_ : bk I a = bk I b), {x : AdelicGeneralLinear E N | x.2.val a b = if a = b then 1 else 0})) := by
    ext x
    simp only [SetLike.mem_coe, mem_adelicUnipotentRadical₂, mem_adelicParabolic, HoldsAtAllPlaces, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, isBlockUnipotentFor]
    constructor
    · rintro ⟨a, b, c⟩
      exact ⟨⟨fun w => (a w).1, fun w => (b w).1, c.1⟩, ⟨fun w => (a w).2, fun w => (b w).2⟩, c.2⟩
    · rintro ⟨⟨a, b, c⟩, ⟨a', b'⟩, c'⟩
      exact ⟨fun w => ⟨a w, a' w⟩, fun w => ⟨b w, b' w⟩, c, c'⟩
  rw [e]
  refine isClosed_coe_adelicParabolic.inter (((isClosed_iInter fun w => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_).inter
    (isClosed_iInter fun w => isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_)).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_))
  · exact isClosed_eq (continuous_realPlace_entry w a b) continuous_const
  · exact isClosed_eq (continuous_complexPlace_entry w a b) continuous_const
  · exact isClosed_eq (continuous_finitePart_entry a b) continuous_const
theorem isClosed_NT : IsClosed ((AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)) := by
  rw [Subgroup.coe_inf]; exact isClosed_NA.inter isClosed_coe_adelicLevi
instance unipotentLevi_locallyCompact : LocallyCompactSpace (AdelicRelativeUnipotent E N I I') := (isClosed_NT (E := E) (I := I) (I' := I')).isClosedEmbedding_subtypeVal.locallyCompactSpace
theorem sFinite_haar_relativeUnipotent [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] : SFinite ν := by
  have : SigmaFinite ν := Measure.IsHaarMeasure.sigmaFinite ν
  infer_instance
def hT (I : Finset ℕ) (t : ProductTestFunction₄ E N) : AdelicGeneralLinear E N → ℂ := ((AdelicLevi₂ E (N := N) I : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)).indicator t.fn
theorem hT_mem {z : AdelicGeneralLinear E N} (hz : z ∈ AdelicLevi₂ E (N := N) I) : hT I t z = t.fn z := Set.indicator_of_mem hz _
theorem hT_ne {z : AdelicGeneralLinear E N} (h : hT I t z ≠ 0) : z ∈ AdelicLevi₂ E (N := N) I ∧ t.fn z ≠ 0 := by
  by_cases m : z ∈ AdelicLevi₂ E (N := N) I
  · exact ⟨m, by rwa [hT_mem m] at h⟩
  · exact absurd (Set.indicator_of_notMem m _) h
theorem twistedConjugate_mem (hs : IsThetaStableBreakSet N I) {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) (p : ↥(RationalLevi E (N := N) I) × ℤ) : FundamentalDomainFolding.yy x p ∈ AdelicLevi₂ E (N := N) I :=
  (AdelicLevi₂ E (N := N) I).mul_mem ((AdelicLevi₂ E (N := N) I).mul_mem ((AdelicLevi₂ E (N := N) I).mul_mem ((AdelicLevi₂ E (N := N) I).inv_mem (adelicInvolution_mem_adelicLevi hs hx)) (rational_mem_adelicLevi p.1.2)) (twoPowScalar_mem p.2)) hx
theorem fin_I (h1 : DegreeInvariance) (hN : 1 ≤ N) (ht : LeviLevelData I I' J R r B Set.univ t) (x : AdelicGeneralLinear E N) :
    (Function.support fun p : ↥(RationalLevi E (N := N) I) × ℤ => hT I t (FundamentalDomainFolding.yy x p)).Finite := by
  obtain ⟨C, hC, hc⟩ := lev_cpt ht
  refine (FundamentalDomainFolding.fin_y (I := I) h1 hN (isCompact_singleton (x := x)) hC).subset fun p hp => ?_
  obtain ⟨a, b⟩ := hT_ne hp
  exact ⟨x, rfl, hc _ a b⟩
theorem ker_hT (hs : IsThetaStableBreakSet N I) {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I) : leviTwistedKernel I t.fn x = leviTwistedKernel I (hT I t) x :=
  tsum_congr fun p => (hT_mem (twistedConjugate_mem hs hx p)).symm
theorem twistedConjugate_continuous (p : ↥(RationalLevi E (N := N) I) × ℤ) : Continuous fun x : AdelicGeneralLinear E N => FundamentalDomainFolding.yy x p := by
  unfold FundamentalDomainFolding.yy
  exact (((FundamentalDomainFolding.continuous_adelicInvolution.inv).mul continuous_const).mul continuous_const).mul continuous_id
theorem meas_ker [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (h1 : DegreeInvariance) (hN : 1 ≤ N) (ht : LeviLevelData I I' J R r B Set.univ t)
    (hJ : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) : Measurable (leviTwistedKernel I (hT I t)) := by
  exact meas_tsum (fun p => (meas_ind ht hJ).comp (twistedConjugate_continuous p).measurable) fun x => summable_of_finite_support (fin_I h1 hN ht x)
def cK (I I' : Finset ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] (ν : Measure (AdelicRelativeUnipotent E N I I')) (t : ProductTestFunction₄ E N) (y : AdelicGeneralLinear E N) : ℂ := ∫ n : AdelicRelativeUnipotent E N I I', hT I t (y * n.1) ∂ν
theorem cK_eq_of_mem_MA [MeasurableSpace (AdelicGeneralLinear E N)] {i : ℕ} (st : Step N I I' i) {ν : Measure (AdelicRelativeUnipotent E N I I')} {y : AdelicGeneralLinear E N} (hy : y ∈ AdelicLevi₂ E (N := N) I') :
    cTh I I' ν t.fn y = cK I I' ν t y :=
  integral_congr_ae (ae_of_all _ fun n => (hT_mem ((AdelicLevi₂ E (N := N) I).mul_mem (mem_of_mem_adelicLevi_step st hy) n.2.2)).symm)
theorem measurable_constantTermKernel [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (ht : LeviLevelData I I' J R r B Set.univ t)
    (hJ : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] : Measurable (cK I I' ν t) := by
  have := sFinite_haar_relativeUnipotent ν
  have hm : Measurable fun p : AdelicGeneralLinear E N × AdelicRelativeUnipotent E N I I' => hT I t (p.1 * p.2.1) :=
    (meas_ind ht hJ).comp (measurable_fst.mul (measurable_subtype_coe.comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right.measurable
theorem exists_isCompact_constantTerm_support {i : ℕ} [MeasurableSpace (AdelicGeneralLinear E N)] (st : Step N I I' i) (ht : LeviLevelData I I' J R r B Set.univ t) :
    ∃ C' : Set (AdelicGeneralLinear E N), IsCompact C' ∧ ∀ y ∈ AdelicLevi₂ E (N := N) I', ∀ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, t.fn (y * n) ≠ 0 → y ∈ C' := by
  obtain ⟨C, hC, hc⟩ := lev_cpt ht
  refine ⟨lvT I' '' (C ∩ (AdelicParabolic₃ E (N := N) I' : Subgroup (AdelicGeneralLinear E N))),
    (hC.inter_right isClosed_coe_adelicParabolic).image_of_continuousOn (continuousOn_totalLeviPart.mono Set.inter_subset_right), fun y hy n hn h => ?_⟩
  have hz : y * n ∈ AdelicLevi₂ E (N := N) I := (AdelicLevi₂ E (N := N) I).mul_mem (mem_of_mem_adelicLevi_step st hy) hn.2
  refine ⟨y * n, ⟨hc _ hz h, (AdelicParabolic₃ E (N := N) I').mul_mem (M_le_Q hy) (N_le_Q hn.1)⟩, ?_⟩
  rw [totalLeviPart_mul (M_le_Q hy) (N_le_Q hn.1), totalLeviPart_of_mem_adelicLevi hy, totalLeviPart_of_mem_unipotentRadical hn.1, mul_one]
theorem ne_of_int [MeasurableSpace (AdelicGeneralLinear E N)] {ν : Measure (AdelicRelativeUnipotent E N I I')} {F : AdelicRelativeUnipotent E N I I' → ℂ} (h : ∫ n, F n ∂ν ≠ 0) : ∃ n, F n ≠ 0 := by
  by_contra c
  push Not at c
  exact h (by simp [c])
theorem fin_I' [MeasurableSpace (AdelicGeneralLinear E N)] (h1 : DegreeInvariance) (hN : 1 ≤ N) (st : Step N I I' i) (ht : LeviLevelData I I' J R r B Set.univ t) (ν : Measure (AdelicRelativeUnipotent E N I I'))
    {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I') :
    (Function.support fun q : ↥(RationalLevi E (N := N) I') × ℤ => cTh I I' ν t.fn (FundamentalDomainFolding.yy x q)).Finite := by
  obtain ⟨C, hC, hc⟩ := exists_isCompact_constantTerm_support st ht
  refine (FundamentalDomainFolding.fin_y (I := I') h1 hN (isCompact_singleton (x := x)) hC).subset fun p hp => ?_
  obtain ⟨n, hn⟩ := ne_of_int hp
  exact ⟨x, rfl, hc _ (twistedConjugate_mem (sym' st) hx p) n.1 n.2 hn⟩
def leviConstantTermKernel (I I' : Finset ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] (ν : Measure (AdelicRelativeUnipotent E N I I')) (t : ProductTestFunction₄ E N) : AdelicGeneralLinear E N → ℂ :=
  ((AdelicLevi₂ E (N := N) I' : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)).indicator (leviTwistedKernel I' (cTh I I' ν t.fn))
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ} {i : ℕ}
  {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {t : ProductTestFunction₄ E N}
theorem revStarInv_unitary {k : GC N} (hk : k.valᴴ * k.val = 1) : (stU k).valᴴ * (stU k).val = 1 := by
  have hi : (k⁻¹).val = k.valᴴ := by
    have : k.valᴴ * k.val * (k⁻¹).val = k.valᴴ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [hk, Matrix.one_mul] at this; exact this
  have e : ∀ a b, (stU k).val a b = k.val a.rev b.rev := fun a b => by
    rw [outerInvolution_apply, hi, conjTranspose_apply, star_star]
  ext a b
  have h2 := congrFun (congrFun hk a.rev) b.rev
  rw [Matrix.mul_apply] at h2 ⊢
  simp only [conjTranspose_apply, e]
  rw [← Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  simp only [conjTranspose_apply] at h2
  rw [h2]
  by_cases c : a = b
  · subst c; simp
  · have : a.rev ≠ b.rev := fun d => c (Fin.rev_injective d)
    simp [c, this]
theorem stU_mem_KU {g : GC N} (h : g ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) : stU g ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) := by
  induction h using Subgroup.closure_induction with
  | mem k hk => exact Subgroup.subset_closure (revStarInv_unitary hk)
  | one => rw [outerInvolution_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [outerInvolution_mul]; exact mul_mem hx hy
  | inv x _ hx => rw [outerInvolution_inv]; exact inv_mem hx
theorem norm_ev_star (v : Pl E) (d : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ‖AutomorphicRepresentationsGL.ev v (star d)‖ = ‖AutomorphicRepresentationsGL.ev (cP v) d‖ := by
  have := AdaptedBasis₂.norm_star (cP v) d
  rwa [conjPlace_conjPlace₆] at this
theorem revStarInv_mem_finiteMaximalCompact {g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (h : g ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) : stU g ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N) := by
  refine AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun a b => ?_, fun a b => ?_⟩
  · have := (SymplecticTransfer.mem_integralGLSubgroup.1 (AutomorphicRepresentationsGL.Loc.mem_Kf.1 h (cP v))).2 b.rev a.rev
    refine le_trans (le_of_eq ?_) this
    show ‖AutomorphicRepresentationsGL.ev v ((stU g).val a b)‖ = ‖AutomorphicRepresentationsGL.ev (cP v) ((g⁻¹).val b.rev a.rev)‖
    rw [outerInvolution_apply, norm_ev_star]
  · have := (SymplecticTransfer.mem_integralGLSubgroup.1 (AutomorphicRepresentationsGL.Loc.mem_Kf.1 h (cP v))).1 b.rev a.rev
    refine le_trans (le_of_eq ?_) this
    show ‖AutomorphicRepresentationsGL.ev v (((stU g)⁻¹).val a b)‖ = ‖AutomorphicRepresentationsGL.ev (cP v) (g.val b.rev a.rev)‖
    rw [outerInvolution_inv_apply, norm_ev_star]
theorem adelicInvolution_mem_maximalCompact {k : AdelicGeneralLinear E N} (h : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) : thJ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N := by
  obtain ⟨a, b, c⟩ := AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 h
  rw [adelicInvolution_eq_revStarInv]
  exact AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun w => (no_real w).elim, fun w => stU_mem_KU (b w), revStarInv_mem_finiteMaximalCompact c⟩
theorem ball_K {R : ℝ} {k y : AdelicGeneralLinear E N} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) : BiinvariantBall R ((thJ k)⁻¹ * y * k) ↔ BiinvariantBall R y := by
  have ht := adelicInvolution_mem_maximalCompact hk
  constructor
  · rintro ⟨a, ha, b, hb, l⟩
    refine ⟨a * (thJ k)⁻¹, mul_mem ha (inv_mem ht), k * b, mul_mem hk hb, ?_⟩
    have : a * (thJ k)⁻¹ * y * (k * b) = a * ((thJ k)⁻¹ * y * k) * b := by group
    rwa [this]
  · rintro ⟨a, ha, b, hb, l⟩
    refine ⟨a * thJ k, mul_mem ha ht, k⁻¹ * b, mul_mem (inv_mem hk) hb, ?_⟩
    have : a * thJ k * ((thJ k)⁻¹ * y * k) * (k⁻¹ * b) = a * y * b := by group
    rwa [this]
theorem fn_inv (ht : LeviLevelData I I' J R r B Set.univ t) {k z : AdelicGeneralLinear E N} (hk : k ∈ LeviMaximalCompact₃ E (N := N) I') (hz : z ∈ AdelicLevi₂ E (N := N) I) :
    t.fn ((thJ k)⁻¹ * z * k) = t.fn z := by
  unfold ProductTestFunction₄.fn
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    obtain ⟨p, q⟩ := complex_component_mem_of_mem_KM hk w
    have := ht.inv w (Set.mem_univ w) (k.1.2 w) p q (z.1.2 w) (component_blockDiagonal_of_mem_adelicLevi hz w)
    rw [localInvolution_eq_revStarInv] at this
    rw [← this, adelicInvolution_eq_revStarInv]
    rfl
  · exact ht.finite_invariance k hk z.2 (snd_blk hz)
theorem cTh_K [MeasurableSpace (AdelicGeneralLinear E N)] (st : Step N I I' i) (ht : LeviLevelData I I' J R r B Set.univ t) {ν : Measure (AdelicRelativeUnipotent E N I I')} {d : AdelicGeneralLinear E N → ℝ}
    (hd : IsMod I I' ν d) {k y : AdelicGeneralLinear E N} (hk : k ∈ LeviMaximalCompact₃ E (N := N) I') (hy : y ∈ AdelicLevi₂ E (N := N) I') :
    cTh I I' ν t.fn ((thJ k)⁻¹ * y * k) = cTh I I' ν t.fn y := by
  have hk' : k⁻¹ ∈ LeviMaximalCompact₃ E (N := N) I' := inv_mem hk
  have h1 := hd.sc (fun v => t.fn (y * v)) k⁻¹ hk'.2
  rw [hd.cpt _ hk'] at h1
  have e : ∀ n : AdelicRelativeUnipotent E N I I', t.fn ((thJ k)⁻¹ * y * k * n.1) = t.fn (y * (k⁻¹⁻¹ * n.1 * k⁻¹)) := fun n => by
    have hm : y * (k⁻¹⁻¹ * n.1 * k⁻¹) ∈ AdelicLevi₂ E (N := N) I := by
      have c := conj_mem st hk'.2 n.2
      exact (AdelicLevi₂ E (N := N) I).mul_mem (mem_of_mem_adelicLevi_step st hy) c.2
    rw [← fn_inv ht hk hm]
    congr 1
    group
  unfold cTh
  simp_rw [e]
  simpa using h1
theorem ker_K [MeasurableSpace (AdelicGeneralLinear E N)] (st : Step N I I' i) (ht : LeviLevelData I I' J R r B Set.univ t) {ν : Measure (AdelicRelativeUnipotent E N I I')} {d : AdelicGeneralLinear E N → ℝ}
    (hd : IsMod I I' ν d) {k x : AdelicGeneralLinear E N} (hk : k ∈ LeviMaximalCompact₃ E (N := N) I') (hx : x ∈ AdelicLevi₂ E (N := N) I') :
    leviTwistedKernel I' (cTh I I' ν t.fn) (x * k) = leviTwistedKernel I' (cTh I I' ν t.fn) x := by
  rw [FundamentalDomainFolding.leviKernel_eq_tsum, FundamentalDomainFolding.leviKernel_eq_tsum]
  refine tsum_congr fun p => ?_
  rw [yy_mul_right]
  exact cTh_K st ht hd hk (twistedConjugate_mem (sym' st) hx p)
theorem ker_Gam (hs : IsThetaStableBreakSet N I') (φ : AdelicGeneralLinear E N → ℂ) {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I') (m : AdelicGeneralLinear E N) :
    leviTwistedKernel I' φ (γ * m) = leviTwistedKernel I' φ m := by
  refine FundamentalDomainFolding.inv_closure (leviTwistedKernel I' φ) ?_ γ hγ m
  rintro s (⟨δ, hδ, rfl⟩ | ⟨z, rfl⟩) m
  · exact ker_rat hs hδ φ m
  · exact ker_sc z φ m
theorem ent_Gam {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I') : γ ∈ AdelicLevi₂ E (N := N) I' := by
  refine (Subgroup.closure_le _).2 ?_ hγ
  rintro s (⟨δ, hδ, rfl⟩ | ⟨z, rfl⟩)
  · exact rational_mem_adelicLevi hδ
  · exact twoPowScalar_mem z
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ} {i : ℕ}
  {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {t : ProductTestFunction₄ E N}
def gq (h2 : DegreeSupermodularNorthcott) (G : (Fin (N / 2) → ℝ) → ℝ) (I' : Finset ℕ) (x : AdelicGeneralLinear E N) : ℝ := G (halfPolygonVector h2 x) * standardFlagPolygonIndicator h2 I' x
theorem degreeFunction_mul_maximalCompact (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (x : AdelicGeneralLinear E N) {k : AdelicGeneralLinear E N} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) : adelicDegreeFunction h2 (x * k) = adelicDegreeFunction h2 x :=
  FundamentalDomainFolding.degreeFunction_ext_apply fun W => (h1 E N x).2.2.1 k hk W
theorem pol_K (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (x : AdelicGeneralLinear E N) {k : AdelicGeneralLinear E N} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) (j : ℕ) : pol h2 (x * k) j = pol h2 x j := by
  unfold pol
  rw [degreeFunction_mul_maximalCompact h1 h2 x hk, (h1 E N x).2.2.1 k hk ⊤]
theorem polygonVector_mul_maximalCompact (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (x : AdelicGeneralLinear E N) {k : AdelicGeneralLinear E N} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) : halfPolygonVector h2 (x * k) = halfPolygonVector h2 x := by
  ext j; unfold halfPolygonVector; rw [pol_K h1 h2 x hk, pol_K h1 h2 x hk]
theorem standardIndicator_mul_maximalCompact (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (x : AdelicGeneralLinear E N) {k : AdelicGeneralLinear E N} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) : standardFlagPolygonIndicator h2 I' (x * k) = standardFlagPolygonIndicator h2 I' x := by
  classical
  unfold standardFlagPolygonIndicator
  rw [degreeFunction_mul_maximalCompact h1 h2 x hk]
  simp only [(h1 E N x).2.2.1 k hk]
theorem gq_mul_of_mem_KA (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (G : (Fin (N / 2) → ℝ) → ℝ) (x : AdelicGeneralLinear E N) {k : AdelicGeneralLinear E N} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) : gq h2 G I' (x * k) = gq h2 G I' x := by
  unfold gq; rw [polygonVector_mul_maximalCompact h1 h2 x hk, standardIndicator_mul_maximalCompact h1 h2 x hk]
theorem le_N (hs : IsThetaStableBreakSet N I') : ∀ j ∈ I', j ≤ N := fun j hj => (hs.1 j hj).2.le
theorem gq_of_mem_GamM (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hs : IsThetaStableBreakSet N I') (G : (Fin (N / 2) → ℝ) → ℝ) {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I') (m : AdelicGeneralLinear E N) :
    gq h2 G I' (γ * m) = gq h2 G I' m := by
  refine FundamentalDomainFolding.inv_closure (gq h2 G I') ?_ γ hγ m
  rintro s (⟨δ, hδ, rfl⟩ | ⟨z, rfl⟩) m
  · unfold gq
    rw [qv_ratG_mul h1, standardIndicator_rational_mul h1 (blockTriangular_of_blockDiagonal (mem_rationalLevi.1 hδ)) (le_N hs)]
  · unfold gq
    rw [qv_sc2_mul, standardIndicator_twoPowScalar_mul z (le_N hs)]
def StandardAttainsBoundedPolygon (h2 : DegreeSupermodularNorthcott) (I' : Finset ℕ) (S : ℝ) (m : AdelicGeneralLinear E N) : Prop := standardFlagPolygonIndicator h2 I' m = 1 ∧ ∀ j, j ≤ N → pol h2 m j ≤ S
theorem Ac_K (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) {S : ℝ} (x : AdelicGeneralLinear E N) {k : AdelicGeneralLinear E N} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) : StandardAttainsBoundedPolygon h2 I' S (x * k) ↔ StandardAttainsBoundedPolygon h2 I' S x := by
  unfold StandardAttainsBoundedPolygon; rw [standardIndicator_mul_maximalCompact h1 h2 x hk]; simp only [pol_K h1 h2 x hk]
theorem Ac_Gam (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hs : IsThetaStableBreakSet N I') {S : ℝ} {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I') (m : AdelicGeneralLinear E N) :
    StandardAttainsBoundedPolygon h2 I' S (γ * m) ↔ StandardAttainsBoundedPolygon h2 I' S m := by
  refine iff_of_eq ?_
  refine FundamentalDomainFolding.inv_closure (StandardAttainsBoundedPolygon h2 I' S) ?_ γ hγ m
  rintro s (⟨δ, hδ, rfl⟩ | ⟨z, rfl⟩) m
  · refine propext ?_
    unfold StandardAttainsBoundedPolygon
    rw [standardIndicator_rational_mul h1 (blockTriangular_of_blockDiagonal (mem_rationalLevi.1 hδ)) (le_N hs)]
    refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [pol_rat h1 _ _ hj]
  · refine propext ?_
    unfold StandardAttainsBoundedPolygon
    rw [standardIndicator_twoPowScalar_mul z (le_N hs)]
    refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [pol_sc _ _ hj]
open Classical in
def cnt (I' : Finset ℕ) (R : ℝ) (m : AdelicGeneralLinear E N) : ℝ≥0∞ := ∑' q : ↥(RationalLevi E (N := N) I') × ℤ, if BiinvariantBall R (FundamentalDomainFolding.yy m q) then 1 else 0
theorem cnt_K {R : ℝ} (hs : IsThetaStableBreakSet N I') (x : AdelicGeneralLinear E N) {k : AdelicGeneralLinear E N} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) : cnt I' R (x * k) = cnt I' R x := by
  classical
  unfold cnt
  refine tsum_congr fun q => ?_
  rw [yy_mul_right]
  simp only [ball_K hk]
theorem cnt_Gam (hs : IsThetaStableBreakSet N I') {R : ℝ} {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I') (m : AdelicGeneralLinear E N) :
    cnt I' R (γ * m) = cnt I' R m := by
  classical
  refine FundamentalDomainFolding.inv_closure (cnt I' R) ?_ γ hγ m
  rintro s (⟨δ, hδ, rfl⟩ | ⟨z, rfl⟩) m
  · have hs' := revStarInv_mem_rationalLevi hs hδ
    let f : ↥(RationalLevi E (N := N) I') → ↥(RationalLevi E (N := N) I') := fun p => ⟨(stU δ)⁻¹ * p.1 * δ, mul_mem (mul_mem (inv_mem hs') p.2) hδ⟩
    let g : ↥(RationalLevi E (N := N) I') → ↥(RationalLevi E (N := N) I') := fun p => ⟨stU δ * p.1 * δ⁻¹, mul_mem (mul_mem hs' p.2) (inv_mem hδ)⟩
    let e : ↥(RationalLevi E (N := N) I') ≃ ↥(RationalLevi E (N := N) I') := ⟨f, g, fun p => Subtype.ext (by simp [f, g, mul_assoc]),
      fun p => Subtype.ext (by simp [f, g, mul_assoc])⟩
    unfold cnt
    rw [← (e.prodCongr (Equiv.refl ℤ)).tsum_eq (fun q => if BiinvariantBall R (FundamentalDomainFolding.yy m q) then (1 : ℝ≥0∞) else 0)]
    refine tsum_congr fun p => ?_
    have : FundamentalDomainFolding.yy (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * m) p = FundamentalDomainFolding.yy m ((e.prodCongr (Equiv.refl ℤ)) p) := by
      show (thJ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * m) =
        (thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ ((stU δ)⁻¹ * p.1.1 * δ) * sc2 E p.2 * m
      rw [adelicInvolution_mul, adelicInvolution_rational, map_mul, map_mul, map_inv, _root_.mul_inv_rev]
      have c := twoPowScalar_mul_comm (N := N) (E := E) p.2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ)
      simp only [mul_assoc]
      rw [← mul_assoc (sc2 E p.2), c]
      simp only [mul_assoc]
    rw [this]
  · unfold cnt
    rw [← ((Equiv.refl ↥(RationalLevi E (N := N) I')).prodCongr (Equiv.addRight (2 * z))).tsum_eq (fun q => if BiinvariantBall R (FundamentalDomainFolding.yy m q) then (1 : ℝ≥0∞) else 0)]
    refine tsum_congr fun p => ?_
    have : FundamentalDomainFolding.yy (sc2 E z * m) p = FundamentalDomainFolding.yy m (((Equiv.refl ↥(RationalLevi E (N := N) I')).prodCongr (Equiv.addRight (2 * z))) p) := by
      show (thJ (sc2 E z * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * (sc2 E z * m) = (thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E (p.2 + 2 * z) * m
      rw [adelicInvolution_mul, adelicInvolution_twoPowScalar, _root_.mul_inv_rev, twoPowScalar_inv, show p.2 + 2 * z = z + p.2 + z by ring, twoPowScalar_add, twoPowScalar_add]
      have c := twoPowScalar_mul_comm (N := N) (E := E) z (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1)
      simp only [mul_assoc]
      rw [← mul_assoc (sc2 E z), c]
      simp only [mul_assoc]
    rw [this]
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ} {i : ℕ}
  {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {t : ProductTestFunction₄ E N}
theorem gaps_term (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hdu : DegreeDuality) (hfl : PolygonSymmetryOfKernelSupport) (st : Step N I I' i) {h : AdelicGeneralLinear E N → ℂ} {R₁ T : ℝ} (hR : 0 ≤ R₁)
    (hS : ∀ z ∈ AdelicLevi₂ E (N := N) I, h z ≠ 0 → lip z ≤ R₁ ∧ lip z⁻¹ ≤ R₁) {x : AdelicGeneralLinear E N} (hx : x ∈ AdelicLevi₂ E (N := N) I)
    {δ : GL (Fin N) E} (hδ : δ ∈ RationalLevi E (N := N) I) {k : ℤ} (hne : h ((thJ x)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * x) ≠ 0)
    (hsum : T ≤ (adelicDegreeFunction h2 x).gap i + (adelicDegreeFunction h2 x).gap (N - i)) (hT : 16 * R₁ * N < T) :
    6 * R₁ * N < (adelicDegreeFunction h2 x).gap i ∧ 6 * R₁ * N < (adelicDegreeFunction h2 x).gap (N - i) := by
  classical
  have hiN : i < N := by have := st.i1; have := st.i2; omega
  have hz : (thJ x)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * x ∈ AdelicLevi₂ E (N := N) I :=
    (AdelicLevi₂ E (N := N) I).mul_mem ((AdelicLevi₂ E (N := N) I).mul_mem ((AdelicLevi₂ E (N := N) I).mul_mem ((AdelicLevi₂ E (N := N) I).inv_mem (adelicInvolution_mem_adelicLevi st.sym hx)) (rational_mem_adelicLevi hδ)) (twoPowScalar_mem k)) hx
  let h' : AdelicGeneralLinear E N → ℂ := fun z => if z ∈ AdelicLevi₂ E (N := N) I then h z else 0
  have hs' : SupportedInLipBall h' R₁ := by
    intro z hz'
    by_cases m : z ∈ AdelicLevi₂ E (N := N) I
    · exact hS z m (by simpa [h', m] using hz')
    · exact absurd (by simp [h', m]) hz'
  have hne' : h' ((thJ x)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * x) ≠ 0 := by simpa [h', hz] using hne
  obtain ⟨_, g, _⟩ := hfl h1 hdu E N h2 h' R₁ x δ k hR hs' hne'
  have a := g i st.i1 hiN
  have b := g (N - i) (by omega) (by have := st.i1; omega)
  rw [show N - (N - i) = i by omega] at b
  have hi : (i : ℝ) ≤ N := by exact_mod_cast hiN.le
  have hi' : ((N - i : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have c1 : R₁ * i ≤ R₁ * N := mul_le_mul_of_nonneg_left hi hR
  have c2 : R₁ * ((N - i : ℕ) : ℝ) ≤ R₁ * N := mul_le_mul_of_nonneg_left hi' hR
  constructor <;> nlinarith
theorem ball_lip {R₁ : ℝ} {y : AdelicGeneralLinear E N} (h : lip y ≤ R₁ ∧ lip y⁻¹ ≤ R₁) : BiinvariantBall R₁ y :=
  ⟨1, one_mem _, 1, one_mem _, by simpa using h⟩
def SeparationHypothesis (h2 : DegreeSupermodularNorthcott) (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (I I' : Finset ℕ) (i : ℕ) (C : ℝ) : Prop :=
  ∀ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, ∀ m ∈ AdelicLevi₂ E (N := N) I', ∀ (δ : GL (Fin N) E) (k : ℤ) (R T : ℝ), 1 ≤ R →
  δ ∈ RationalLevi E (N := N) I' → BiinvariantBall R ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * m) → standardFlagPolygonIndicator h2 I' (n * m) = 1 → C * R ≤ T →
  T ≤ (adelicDegreeFunction h2 (n * m)).gap i + (adelicDegreeFunction h2 (n * m)).gap (N - i) →
  standardFlagPolygonIndicator h2 I' m = 1 ∧ T / 2 - C * R ≤ (adelicDegreeFunction h2 m).gap i ∧ T / 2 - C * R ≤ (adelicDegreeFunction h2 m).gap (N - i)
theorem abs_gq_le_one {h2 : DegreeSupermodularNorthcott} {G : (Fin (N / 2) → ℝ) → ℝ} (hG : ∀ y, |G y| ≤ 1) (x : AdelicGeneralLinear E N) : |gq h2 G I' x| ≤ 1 := by
  classical
  unfold gq standardFlagPolygonIndicator
  split_ifs
  · simpa using hG _
  · simp
theorem ne_zero_and_stdI_of_gq_ne_zero {h2 : DegreeSupermodularNorthcott} {G : (Fin (N / 2) → ℝ) → ℝ} {x : AdelicGeneralLinear E N} (h : gq h2 G I' x ≠ 0) : G (halfPolygonVector h2 x) ≠ 0 ∧ standardFlagPolygonIndicator h2 I' x = 1 := by
  classical
  unfold gq at h
  refine ⟨left_ne_zero_of_mul h, ?_⟩
  have := right_ne_zero_of_mul h
  unfold standardFlagPolygonIndicator at this ⊢
  split_ifs at this ⊢
  · rfl
  · exact absurd rfl this
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ} {i : ℕ}
  {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {t : ProductTestFunction₄ E N}
theorem arg_ball [MeasurableSpace (AdelicGeneralLinear E N)] (hN : 1 ≤ N) (st : Step N I I' i) (ht : LeviLevelData I I' J R r B Set.univ t) (hR : 1 ≤ R)
    {C' : Set (AdelicGeneralLinear E N)} (hc : ∀ y ∈ AdelicLevi₂ E (N := N) I', ∀ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, t.fn (y * n) ≠ 0 → y ∈ C') {n m u : AdelicGeneralLinear E N}
    (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (hm : m ∈ AdelicLevi₂ E (N := N) I') (hu : u ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (q : ↥(RationalLevi E (N := N) I') × ℤ)
    (hne : t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ q.1.1 * u * sc2 E q.2 * (n * m)) ≠ 0) :
    FundamentalDomainFolding.yy m q ∈ C' ∧ BiinvariantBall (cL N E * R) (FundamentalDomainFolding.yy m q) := by
  have hb := van st (fun z hz h => lev_lip hN ht hR hz h) hn hm q.1.2 hu hne
  refine ⟨?_, ball_lip hb⟩
  rw [arg_eq] at hne
  exact hc _ (twistedConjugate_mem (sym' st) hm q) _
    (conj_mem st hm ((AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I).mul_mem ((AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I).mul_mem (head_mem st hn q.1.2) hu) hn)) hne
theorem constantTerm_ball_of_levH [MeasurableSpace (AdelicGeneralLinear E N)] (hN : 1 ≤ N) (st : Step N I I' i) (ht : LeviLevelData I I' J R r B Set.univ t) (hR : 1 ≤ R)
    {C' : Set (AdelicGeneralLinear E N)} (hc : ∀ y ∈ AdelicLevi₂ E (N := N) I', ∀ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, t.fn (y * n) ≠ 0 → y ∈ C') {ν : Measure (AdelicRelativeUnipotent E N I I')}
    {y : AdelicGeneralLinear E N} (hy : y ∈ AdelicLevi₂ E (N := N) I') (hne : cTh I I' ν t.fn y ≠ 0) : y ∈ C' ∧ BiinvariantBall (cL N E * R) y := by
  obtain ⟨n, hn⟩ := ne_of_int hne
  refine ⟨hc y hy n.1 n.2 hn, ball_lip ?_⟩
  obtain ⟨a, b⟩ := lev_lip hN ht hR ((AdelicLevi₂ E (N := N) I).mul_mem (mem_of_mem_adelicLevi_step st hy) n.2.2) hn
  obtain ⟨c, d⟩ := lip_block hy n.2.1
  exact ⟨c.trans a, d.trans b⟩
theorem ex_term {ι : Type} {f : ι → ℂ} (h : ∑' a, f a ≠ 0) : ∃ a, f a ≠ 0 := by
  by_contra c
  push Not at c
  exact h (by simp [c])
theorem sq_ne {n m : AdelicGeneralLinear E N} (q : ↥(RationalLevi E (N := N) I') × ℤ)
    (h : (∑' η : ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I), t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (q.1.1 * η.1) * sc2 E q.2 * (n * m))) ≠ 0) :
    ∃ η : ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I), t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ q.1.1 * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η.1 * sc2 E q.2 * (n * m)) ≠ 0 := by
  obtain ⟨η, hη⟩ := ex_term h
  refine ⟨η, ?_⟩
  have e := mul_assoc (thJ (n * m))⁻¹ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ q.1.1) (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η.1)
  simp only [map_mul, ← e] at hη
  exact hη
theorem rat_N {i : ℕ} (st : Step N I I' i) (η : ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I)) : AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ η.1 ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I :=
  ⟨rational_mem_adelicUnipotentRadical η.2.1, rational_mem_adelicLevi η.2.2⟩
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ} {i : ℕ}
  {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {t : ProductTestFunction₄ E N}
def PoissonEstimate (h2 : DegreeSupermodularNorthcott) [MeasurableSpace (AdelicGeneralLinear E N)] (I I' : Finset ℕ) (i : ℕ) (ν : Measure (AdelicRelativeUnipotent E N I I')) (t : ProductTestFunction₄ E N) (c₁ g₀ S e₀ : ℝ) : Prop :=
  ∀ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, ∀ m ∈ AdelicLevi₂ E (N := N) I', ∀ δ ∈ RationalLevi E (N := N) I', ∀ k : ℤ,
  standardFlagPolygonIndicator h2 I' m = 1 → g₀ ≤ (adelicDegreeFunction h2 m).gap i → g₀ ≤ (adelicDegreeFunction h2 m).gap (N - i) → (∀ j, j ≤ N → pol h2 m j ≤ S) →
  ‖(∑' η : ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I), t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (δ * η.1) * sc2 E k * (n * m))) -
    c₁ * ∫ u : AdelicRelativeUnipotent E N I I', t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * u.1 * sc2 E k * (n * m)) ∂ν‖ ≤ e₀
theorem term_bd (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hhn : GapsAgreeUnderUnipotent) (hN : 1 ≤ N) (st : Step N I I' i) {Cs : ℝ} (hsep : SeparationHypothesis h2 E N I I' i Cs)
    [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] {ν : Measure (AdelicRelativeUnipotent E N I I')} [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
    {d : AdelicGeneralLinear E N → ℝ} (hd : IsMod I I' ν d) (ht : LeviLevelData I I' J R r B Set.univ t) (hR : 1 ≤ R)
    {G : (Fin (N / 2) → ℝ) → ℝ} {T S g₀ e₀ c₁ : ℝ} (hG1 : ∀ y, |G y| ≤ 1)
    (hgap : ∀ m ∈ AdelicLevi₂ E (N := N) I, G (halfPolygonVector h2 m) ≠ 0 → T ≤ (adelicDegreeFunction h2 m).gap i + (adelicDegreeFunction h2 m).gap (N - i))
    (hGS : ∀ m : AdelicGeneralLinear E N, G (halfPolygonVector h2 m) ≠ 0 → ∀ j, j ≤ N → pol h2 m j ≤ S) (hT2 : Cs * (cL N E * R) ≤ T)
    (hg₀ : g₀ ≤ T / 2 - Cs * (cL N E * R)) (hg₀p : 0 < g₀) (he₀ : 0 ≤ e₀) (hP : PoissonEstimate h2 I I' i ν t c₁ g₀ S e₀)
    (hR₁ : 1 ≤ cL N E * R) {C' : Set (AdelicGeneralLinear E N)} (hc : ∀ y ∈ AdelicLevi₂ E (N := N) I', ∀ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, t.fn (y * n) ≠ 0 → y ∈ C')
    {n m : AdelicGeneralLinear E N} (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (hm : m ∈ AdelicLevi₂ E (N := N) I') (q : ↥(RationalLevi E (N := N) I') × ℤ) (hb : BiinvariantBall (cL N E * R) (FundamentalDomainFolding.yy m q))
    (hor : gq h2 G I' (n * m) ≠ 0 ∨ gq h2 G I' m ≠ 0) :
    StandardAttainsBoundedPolygon h2 I' S m ∧ gq h2 G I' (n * m) = gq h2 G I' m ∧
    ‖(∑' η : ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I), t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (q.1.1 * η.1) * sc2 E q.2 * (n * m))) -
      c₁ * (d m * cTh I I' ν t.fn (FundamentalDomainFolding.yy m q))‖ ≤ e₀ := by
  have hxI : n * m ∈ AdelicLevi₂ E (N := N) I := (AdelicLevi₂ E (N := N) I).mul_mem hn.2 (mem_of_mem_adelicLevi_step st hm)
  have key : standardFlagPolygonIndicator h2 I' m = 1 ∧ T / 2 - Cs * (cL N E * R) ≤ (adelicDegreeFunction h2 m).gap i ∧ T / 2 - Cs * (cL N E * R) ≤ (adelicDegreeFunction h2 m).gap (N - i) := by
    rcases hor with h | h
    · obtain ⟨a, b⟩ := ne_zero_and_stdI_of_gq_ne_zero h
      exact hsep n hn m hm q.1.1 q.2 _ T hR₁ q.1.2 hb b hT2 (hgap _ hxI a)
    · obtain ⟨a, b⟩ := ne_zero_and_stdI_of_gq_ne_zero h
      have h1m : (1 : AdelicGeneralLinear E N) * m = m := one_mul m
      refine hsep 1 (one_mem _) m hm q.1.1 q.2 _ T hR₁ q.1.2 hb (by rwa [h1m]) hT2 ?_
      rw [h1m]; exact hgap _ (mem_of_mem_adelicLevi_step st hm) a
  obtain ⟨s1, s2, s3⟩ := key
  have p1 : 0 < (adelicDegreeFunction h2 m).gap i := by linarith
  have p2 : 0 < (adelicDegreeFunction h2 m).gap (N - i) := by linarith
  obtain ⟨e1, e2, _⟩ := hhn h1 h2 E N I I' i st n hn m hm (Or.inr ⟨s1, p1, p2⟩)
  have eq : halfPolygonVector h2 (n * m) = halfPolygonVector h2 m := by
    ext j
    have := j.2
    unfold halfPolygonVector
    rw [e2 _ (by omega), e2 _ (by omega)]
  have eg : gq h2 G I' (n * m) = gq h2 G I' m := by unfold gq; rw [eq, e1]
  have hg : gq h2 G I' m ≠ 0 := by
    rcases hor with h | h
    · rwa [eg] at h
    · exact h
  have hGm := (ne_zero_and_stdI_of_gq_ne_zero hg).1
  refine ⟨⟨s1, hGS m hGm⟩, eg, ?_⟩
  have := hP n hn m hm q.1.1 q.1.2 q.2 s1 (by linarith) (by linarith) (hGS m hGm)
  rwa [mainL st hd t.fn hn hm q.1.2 q.2] at this
open Classical in
theorem pw (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hdu : DegreeDuality) (hfl : PolygonSymmetryOfKernelSupport) (hl : ParabolicLeviDecomposition) (hflq : OnlyParabolicContributes) (hhn : GapsAgreeUnderUnipotent) (hN : 1 ≤ N) (st : Step N I I' i) {Cs : ℝ}
    (hsep : SeparationHypothesis h2 E N I I' i Cs) [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] {ν : Measure (AdelicRelativeUnipotent E N I I')} [ν.IsMulLeftInvariant]
    [ν.IsMulRightInvariant] {d : AdelicGeneralLinear E N → ℝ} (hd : IsMod I I' ν d) (ht : LeviLevelData I I' J R r B Set.univ t) (hR : 1 ≤ R)
    {G : (Fin (N / 2) → ℝ) → ℝ} {T S g₀ e₀ c₁ : ℝ} (hG1 : ∀ y, |G y| ≤ 1)
    (hgap : ∀ m ∈ AdelicLevi₂ E (N := N) I, G (halfPolygonVector h2 m) ≠ 0 → T ≤ (adelicDegreeFunction h2 m).gap i + (adelicDegreeFunction h2 m).gap (N - i))
    (hGS : ∀ m : AdelicGeneralLinear E N, G (halfPolygonVector h2 m) ≠ 0 → ∀ j, j ≤ N → pol h2 m j ≤ S) (hT1 : 16 * (cL N E * R) * N < T) (hT2 : Cs * (cL N E * R) ≤ T)
    (hg₀ : g₀ ≤ T / 2 - Cs * (cL N E * R)) (hg₀p : 0 < g₀) (he₀ : 0 ≤ e₀) (hP : PoissonEstimate h2 I I' i ν t c₁ g₀ S e₀)
    (hR₁ : 1 ≤ cL N E * R) {n m : AdelicGeneralLinear E N} (hn : n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (hm : m ∈ AdelicLevi₂ E (N := N) I') :
    ‖(gq h2 G I' (n * m) : ℂ) * leviTwistedKernel I t.fn (n * m) - c₁ * ((gq h2 G I' m : ℂ) * d m * leviTwistedKernel I' (cTh I I' ν t.fn) m)‖ₑ ≤
      ENNReal.ofReal e₀ * (if StandardAttainsBoundedPolygon h2 I' S m then cnt I' (cL N E * R) m else 0) := by
  obtain ⟨C', hC', hc⟩ := exists_isCompact_constantTerm_support st ht
  have hxI : n * m ∈ AdelicLevi₂ E (N := N) I := (AdelicLevi₂ E (N := N) I).mul_mem hn.2 (mem_of_mem_adelicLevi_step st hm)
  have hS : ∀ z ∈ AdelicLevi₂ E (N := N) I, t.fn z ≠ 0 → lip z ≤ cL N E * R ∧ lip z⁻¹ ≤ cL N E * R := fun z hz h => lev_lip hN ht hR hz h
  have hF := FundamentalDomainFolding.fin_y (I := I') h1 hN (isCompact_singleton (x := m)) hC'
  obtain ⟨Sq, hSq⟩ : ∃ Sq : ↥(RationalLevi E (N := N) I') × ℤ → ℂ, ∀ q, Sq q =
    ∑' η : ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I), t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (q.1.1 * η.1) * sc2 E q.2 * (n * m)) := ⟨_, fun _ => rfl⟩
  obtain ⟨Iq, hIq⟩ : ∃ Iq : ↥(RationalLevi E (N := N) I') × ℤ → ℂ, ∀ q, Iq q = cTh I I' ν t.fn (FundamentalDomainFolding.yy m q) := ⟨_, fun _ => rfl⟩
  have aS : ∀ q, Sq q ≠ 0 → FundamentalDomainFolding.yy m q ∈ C' ∧ BiinvariantBall (cL N E * R) (FundamentalDomainFolding.yy m q) := fun q h => by
    rw [hSq] at h
    obtain ⟨η, hη⟩ := sq_ne q h
    exact arg_ball hN st ht hR hc hn hm (rat_N st η) q hη
  have aI : ∀ q, Iq q ≠ 0 → FundamentalDomainFolding.yy m q ∈ C' ∧ BiinvariantBall (cL N E * R) (FundamentalDomainFolding.yy m q) := fun q h => by
    rw [hIq] at h
    exact constantTerm_ball_of_levH hN st ht hR hc (twistedConjugate_mem (sym' st) hm q) h
  have s1 : Summable Sq := summable_of_finite_support (hF.subset fun q hq => ⟨m, rfl, (aS q hq).1⟩)
  have s2 : Summable Iq := summable_of_finite_support (hF.subset fun q hq => ⟨m, rfl, (aI q hq).1⟩)
  have step1 : (gq h2 G I' (n * m) : ℂ) * leviTwistedKernel I t.fn (n * m) = (gq h2 G I' (n * m) : ℂ) * ∑' q, Sq q := by
    by_cases hg : gq h2 G I' (n * m) = 0
    · simp [hg]
    obtain ⟨a, b⟩ := ne_zero_and_stdI_of_gq_ne_zero hg
    have hR0 : 0 ≤ cL N E * R := by linarith
    have hfin : (Function.support fun p : ↥(RationalLevi E (N := N) I) × ℤ => t.fn (FundamentalDomainFolding.yy (n * m) p)).Finite := by
      refine (fin_I h1 hN ht (n * m)).subset fun p hp => ?_
      show hT I t (FundamentalDomainFolding.yy (n * m) p) ≠ 0
      rw [hT_mem (twistedConjugate_mem st.sym hxI p)]; exact hp
    have hq : ∀ p : ↥(RationalLevi E (N := N) I) × ℤ, t.fn (FundamentalDomainFolding.yy (n * m) p) ≠ 0 → p.1.1 ∈ RationalParabolic₃ E (N := N) I' := fun p hp => by
      obtain ⟨g1, g2⟩ := gaps_term h1 h2 hdu hfl st hR0 hS hxI p.1.2 hp (hgap _ hxI a) hT1
      exact hflq h1 h2 hdu hfl E N I I' i st t.fn _ (n * m) p.1.1 p.2 hR0 hS hxI p.1.2 b g1 g2 hp
    rw [ker_regroup st hl t.fn (n * m) hfin hq]
    simp_rw [hSq]
  have step2 : leviTwistedKernel I' (cTh I I' ν t.fn) m = ∑' q, Iq q := by
    simp_rw [hIq]; rfl
  have e : (gq h2 G I' (n * m) : ℂ) * leviTwistedKernel I t.fn (n * m) - c₁ * ((gq h2 G I' m : ℂ) * d m * leviTwistedKernel I' (cTh I I' ν t.fn) m) =
      ∑' q, ((gq h2 G I' (n * m) : ℂ) * Sq q - (c₁ * ((gq h2 G I' m : ℂ) * d m)) * Iq q) := by
    rw [(s1.mul_left _).tsum_sub (s2.mul_left _), tsum_mul_left, tsum_mul_left, step1, step2]
    ring
  rw [e]
  have hterm : ∀ q, ‖(gq h2 G I' (n * m) : ℂ) * Sq q - (c₁ * ((gq h2 G I' m : ℂ) * d m)) * Iq q‖ₑ ≤
      if StandardAttainsBoundedPolygon h2 I' S m then ENNReal.ofReal e₀ * (if BiinvariantBall (cL N E * R) (FundamentalDomainFolding.yy m q) then 1 else 0) else 0 := fun q => by
    by_cases hb : BiinvariantBall (cL N E * R) (FundamentalDomainFolding.yy m q)
    · by_cases hor : gq h2 G I' (n * m) ≠ 0 ∨ gq h2 G I' m ≠ 0
      · obtain ⟨hA, eg, hbd⟩ := term_bd h1 h2 hhn hN st hsep hd ht hR hG1 hgap hGS hT2 hg₀ hg₀p he₀ hP hR₁ hc hn hm q hb hor
        rw [if_pos hA, if_pos hb, mul_one, eg]
        have e2 : (gq h2 G I' m : ℂ) * Sq q - (c₁ * ((gq h2 G I' m : ℂ) * d m)) * Iq q = (gq h2 G I' m : ℂ) * (Sq q - c₁ * (d m * Iq q)) := by ring
        rw [e2, ← ofReal_norm, norm_mul, Complex.norm_real, hSq, hIq]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖gq h2 G I' m‖ * _ ≤ 1 * e₀ := mul_le_mul (abs_gq_le_one hG1 m) hbd (norm_nonneg _) zero_le_one
          _ = e₀ := one_mul _
      · push Not at hor
        simp [hor.1, hor.2]
    · have z1 : Sq q = 0 := by
        by_contra c; exact hb (aS q c).2
      have z2 : Iq q = 0 := by
        by_contra c; exact hb (aI q c).2
      simp [z1, z2]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  by_cases hA : StandardAttainsBoundedPolygon h2 I' S m
  · rw [if_pos hA]
    unfold cnt
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun q => ?_
    have := hterm q
    rwa [if_pos hA] at this
  · rw [if_neg hA, mul_zero]
    have z : ∀ q, ‖(gq h2 G I' (n * m) : ℂ) * Sq q - (c₁ * ((gq h2 G I' m : ℂ) * d m)) * Iq q‖ₑ = 0 := fun q => by
      have := hterm q
      rw [if_neg hA] at this
      exact nonpos_iff_eq_zero.1 this
    simp_rw [z]
    simp
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ} {i : ℕ}
  {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {t : ProductTestFunction₄ E N}
theorem measurable_parabolicKernel [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (h1 : DegreeInvariance) (hN : 1 ≤ N) (st : Step N I I' i)
    (ht : LeviLevelData I I' J R r B Set.univ t) (hJ : IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))) (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] :
    Measurable (leviConstantTermKernel I I' ν t) := by
  have e : leviConstantTermKernel I I' ν t = fun x => ∑' q : ↥(RationalLevi E (N := N) I') × ℤ,
      ((AdelicLevi₂ E (N := N) I' : Subgroup (AdelicGeneralLinear E N)) : Set (AdelicGeneralLinear E N)).indicator (fun x => cK I I' ν t (FundamentalDomainFolding.yy x q)) x := by
    ext1 x
    by_cases hx : x ∈ AdelicLevi₂ E (N := N) I'
    · unfold leviConstantTermKernel
      rw [Set.indicator_of_mem hx, FundamentalDomainFolding.leviKernel_eq_tsum]
      refine tsum_congr fun q => ?_
      rw [Set.indicator_of_mem hx]
      exact cK_eq_of_mem_MA st (twistedConjugate_mem (sym' st) hx q)
    · unfold leviConstantTermKernel
      rw [Set.indicator_of_notMem hx]
      simp [Set.indicator_of_notMem hx]
  rw [e]
  refine meas_tsum (fun q => ?_) fun x => ?_
  · exact ((measurable_constantTermKernel ht hJ ν).comp (twistedConjugate_continuous q).measurable).indicator isClosed_coe_adelicLevi.measurableSet
  · by_cases hx : x ∈ AdelicLevi₂ E (N := N) I'
    · refine summable_of_finite_support ((fin_I' h1 hN st ht ν hx).subset fun q hq => ?_)
      have := hq
      simp only [Function.mem_support] at this ⊢
      rwa [Set.indicator_of_mem hx, ← cK_eq_of_mem_MA st (twistedConjugate_mem (sym' st) hx q)] at this
    · simp only [Set.indicator_of_notMem hx]
      exact summable_zero
theorem fn_bd (hB : 1 ≤ B) (ht : LeviLevelData I I' J R r B Set.univ t) {z : AdelicGeneralLinear E N} (hz : z ∈ AdelicLevi₂ E (N := N) I) :
    ‖t.fn z‖ ≤ B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) := by
  unfold ProductTestFunction₄.fn
  rw [norm_mul, norm_prod, pow_succ]
  refine mul_le_mul ?_ (ht.finite_bound₂ _ (snd_blk hz)) (norm_nonneg _) (by positivity)
  calc ∏ w, ‖t.fi w (z.1.2 w)‖ ≤ ∏ w : AutomorphicRepresentationsGL.CP E, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => by
        have := ht.bd w (Set.mem_univ w) [] (by simp) (by simp) _ (component_blockDiagonal_of_mem_adelicLevi hz w)
        simpa [iteratedRightDeriv] using this
    _ = B ^ Fintype.card (AutomorphicRepresentationsGL.CP E) := by simp
theorem cTh_bd [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (st : Step N I I' i) (hB : 1 ≤ B) (ht : LeviLevelData I I' J R r B Set.univ t)
    (ν : Measure (AdelicRelativeUnipotent E N I I')) [ν.IsHaarMeasure] : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ AdelicLevi₂ E (N := N) I', ‖cTh I I' ν t.fn y‖ ≤ M := by
  obtain ⟨C, hC, hc⟩ := lev_cpt ht
  obtain ⟨C', hC', hc'⟩ := exists_isCompact_constantTerm_support st ht
  have hK : IsCompact (C'⁻¹ * C) := hC'.inv.mul hC
  have hce : Topology.IsClosedEmbedding (Subtype.val : AdelicRelativeUnipotent E N I I' → AdelicGeneralLinear E N) := (isClosed_NT (E := E) (I := I) (I' := I')).isClosedEmbedding_subtypeVal
  have hK2 : IsCompact (Subtype.val ⁻¹' (C'⁻¹ * C) : Set (AdelicRelativeUnipotent E N I I')) := hce.isCompact_preimage hK
  obtain ⟨K2, hK2d⟩ : ∃ K2, K2 = (Subtype.val ⁻¹' (C'⁻¹ * C) : Set (AdelicRelativeUnipotent E N I I')) := ⟨_, rfl⟩
  rw [← hK2d] at hK2
  have hf : ν K2 ≠ ⊤ := hK2.measure_lt_top.ne
  refine ⟨B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * ν.real K2, by positivity, fun y hy => ?_⟩
  by_cases hz : cTh I I' ν t.fn y = 0
  · rw [hz, norm_zero]; positivity
  obtain ⟨n₀, hn₀⟩ := ne_of_int hz
  have hyC : y ∈ C' := hc' y hy n₀.1 n₀.2 hn₀
  have hb : ∀ n : AdelicRelativeUnipotent E N I I', ‖t.fn (y * n.1)‖ ≤ K2.indicator (fun _ => B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1)) n := fun n => by
    have hm : y * n.1 ∈ AdelicLevi₂ E (N := N) I := (AdelicLevi₂ E (N := N) I).mul_mem (mem_of_mem_adelicLevi_step st hy) n.2.2
    by_cases h : t.fn (y * n.1) = 0
    · rw [h, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · have : n ∈ K2 := by
        rw [hK2d]
        refine Set.mem_mul.2 ⟨y⁻¹, Set.inv_mem_inv.2 (by simpa using hyC), _, hc _ hm h, by group⟩
      rw [Set.indicator_of_mem this]
      exact fn_bd hB ht hm
  have hm : MeasurableSet K2 := hK2.measurableSet
  have h3 : ‖cTh I I' ν t.fn y‖ₑ ≤ ENNReal.ofReal (B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1)) * ν K2 := by
    calc ‖cTh I I' ν t.fn y‖ₑ ≤ ∫⁻ n : AdelicRelativeUnipotent E N I I', ‖t.fn (y * n.1)‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ n : AdelicRelativeUnipotent E N I I', K2.indicator (fun _ => ENNReal.ofReal (B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1))) n ∂ν := by
        refine lintegral_mono fun n => ?_
        rw [← ofReal_norm]
        by_cases hn : n ∈ K2
        · rw [Set.indicator_of_mem hn]
          have := hb n
          rw [Set.indicator_of_mem hn] at this
          exact ENNReal.ofReal_le_ofReal this
        · rw [Set.indicator_of_notMem hn]
          have := hb n
          rw [Set.indicator_of_notMem hn] at this
          simp [le_antisymm this (norm_nonneg _)]
      _ = _ := lintegral_indicator_const hm _
  have h4 : ENNReal.ofReal (B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1)) * ν K2 = ENNReal.ofReal (B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * ν.real K2) := by
    rw [ENNReal.ofReal_mul (by positivity), measureReal_def, ENNReal.ofReal_toReal hf]
  rw [h4, ← ofReal_norm] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
open Classical in
def wF (h2 : DegreeSupermodularNorthcott) (I' : Finset ℕ) (S R₁ : ℝ) (m : AdelicGeneralLinear E N) : ℝ≥0∞ := if StandardAttainsBoundedPolygon h2 I' S m then cnt I' R₁ m else 0
theorem wF_Gam (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hs : IsThetaStableBreakSet N I') {S R₁ : ℝ} {γ : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I') (m : AdelicGeneralLinear E N) :
    wF h2 I' S R₁ (γ * m) = wF h2 I' S R₁ m := by
  classical
  unfold wF
  simp only [Ac_Gam h1 h2 hs hγ m, cnt_Gam hs hγ m]
theorem wF_K (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hs : IsThetaStableBreakSet N I') {S R₁ : ℝ} {k : AdelicGeneralLinear E N} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N) (m : AdelicGeneralLinear E N) :
    wF h2 I' S R₁ (m * k) = wF h2 I' S R₁ m := by
  classical
  unfold wF
  simp only [Ac_K h1 h2 m hk, cnt_K hs m hk]
theorem meas_wF [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (hs : IsThetaStableBreakSet N I') (S R₁ : ℝ) :
    Measurable (wF (E := E) (N := N) h2 I' S R₁) := by
  classical
  have hc : Measurable (cnt (E := E) (N := N) I' R₁) := by
    refine Measurable.ennreal_tsum fun q => ?_
    exact Measurable.ite ((isClosed_biinvariantBall R₁).measurableSet.preimage (twistedConjugate_continuous q).measurable) measurable_const measurable_const
  have hA : MeasurableSet {m : AdelicGeneralLinear E N | StandardAttainsBoundedPolygon h2 I' S m} := by
    have e : {m : AdelicGeneralLinear E N | StandardAttainsBoundedPolygon h2 I' S m} = {m | standardFlagPolygonIndicator h2 I' m = 1} ∩ ⋂ (j : Fin (N + 1)), {m | pol h2 m j ≤ S} := by
      ext m
      simp only [StandardAttainsBoundedPolygon, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr_right fun _ => ⟨fun h j => h j (by have := j.2; omega), fun h j hj => h ⟨j, by omega⟩⟩
    rw [e]
    refine ((measurable_standardIndicator h1 h2 (le_N hs)) (measurableSet_singleton 1)).inter (MeasurableSet.iInter fun j => ?_)
    exact measurableSet_le (meas_pol h1 h2 (by have := j.2; omega)) measurable_const
  exact Measurable.ite hA hc measurable_const
def RlP (E : Type) [Field E] [NumberField E] {N : ℕ} (I I' : Finset ℕ) (x y : AdelicGeneralLinear E N) : Prop :=
  x ∈ AdelicRelativeParabolic E (N := N) I I' ∧ ((∃ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, y = n * x) ∨ (∃ γ ∈ RationalLeviTwoPowerGroup E (N := N) I', y = γ * x) ∨ ∃ k ∈ LeviMaximalCompact₃ E (N := N) I', y = x * k)
theorem totalLeviPart_mem {x : AdelicGeneralLinear E N} (h : x ∈ AdelicParabolic₃ E (N := N) I') : lvT I' x ∈ AdelicLevi₂ E (N := N) I' := by
  rw [totalLeviPart_of_mem_adelicParabolic h]; exact adelicLeviPart_mem _
theorem lift_inv {Z : Type} {F : AdelicGeneralLinear E N → Z} (hG : ∀ γ ∈ RationalLeviTwoPowerGroup E (N := N) I', ∀ m ∈ AdelicLevi₂ E (N := N) I', F (γ * m) = F m)
    (hK : ∀ k ∈ LeviMaximalCompact₃ E (N := N) I', ∀ m ∈ AdelicLevi₂ E (N := N) I', F (m * k) = F m) (x y : AdelicGeneralLinear E N) (h : RlP E I I' x y) :
    F (lvT I' x) = F (lvT I' y) := by
  obtain ⟨hx, h | h | h⟩ := h
  · obtain ⟨n, hn, rfl⟩ := h
    rw [totalLeviPart_mul (N_le_Q hn.1) hx.1, totalLeviPart_of_mem_unipotentRadical hn.1, one_mul]
  · obtain ⟨γ, hγ, rfl⟩ := h
    have hm := ent_Gam hγ
    rw [totalLeviPart_mul (M_le_Q hm) hx.1, totalLeviPart_of_mem_adelicLevi hm, hG γ hγ _ (totalLeviPart_mem hx.1)]
  · obtain ⟨k, hk, rfl⟩ := h
    rw [totalLeviPart_mul hx.1 (M_le_Q hk.2), totalLeviPart_of_mem_adelicLevi hk.2, hK k hk _ (totalLeviPart_mem hx.1)]
open Classical in
theorem I0_bd {h2 : DegreeSupermodularNorthcott} [MeasurableSpace (AdelicGeneralLinear E N)] {μ' : Measure (AdelicLeviType E N I')} {α' : AdelicLeviType E N I' → ℝ} {S R₁ Cc : ℝ} (hS : 0 ≤ S)
    (h : ∫⁻ m : AdelicLeviType E N I', ENNReal.ofReal (α' m) * (if ∀ j, j ≤ N → pol h2 (m : AdelicGeneralLinear E N) j ≤ S + 1 then
      ∑' p : ↥(RationalLevi E (N := N) I') × ℤ, (if BiinvariantBall R₁ ((thJ (m : AdelicGeneralLinear E N))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * (m : AdelicGeneralLinear E N)) then 1 else 0) else 0) ∂μ'
        ≤ ENNReal.ofReal (Real.exp (Cc * (R₁ + (S + 1))))) :
    ∫⁻ m : AdelicLeviType E N I', ENNReal.ofReal (α' m) * wF h2 I' S R₁ (m : AdelicGeneralLinear E N) ∂μ' ≤ ENNReal.ofReal (Real.exp (Cc * (R₁ + (S + 1)))) := by
  refine le_trans (lintegral_mono fun m => mul_le_mul_right ?_ _) h
  unfold wF
  by_cases hA : StandardAttainsBoundedPolygon h2 I' S (m : AdelicGeneralLinear E N)
  · rw [if_pos hA, if_pos fun j hj => (hA.2 j hj).trans (by linarith)]
    exact le_rfl
  · rw [if_neg hA]; exact bot_le
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace WeightedUnfolding
open FundamentalDomainFolding UnitaryLift
variable {N : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {I I' : Finset ℕ} {i : ℕ}
  {J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} {R B : ℝ} {r : ℕ} {t : ProductTestFunction₄ E N}
def Phi (h2 : DegreeSupermodularNorthcott) (G : (Fin (N / 2) → ℝ) → ℝ) (I I' : Finset ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] (ν : Measure (AdelicRelativeUnipotent E N I I')) (t : ProductTestFunction₄ E N)
    (d : AdelicGeneralLinear E N → ℝ) (m : AdelicGeneralLinear E N) : ℂ := (gq h2 G I' m : ℂ) * d m * leviConstantTermKernel I I' ν t m
section
variable [MeasurableSpace (AdelicGeneralLinear E N)] {h2 : DegreeSupermodularNorthcott} {G : (Fin (N / 2) → ℝ) → ℝ} {ν : Measure (AdelicRelativeUnipotent E N I I')} {d : AdelicGeneralLinear E N → ℝ}
theorem kP_mem_of_mem_MA {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I') : leviConstantTermKernel I I' ν t m = leviTwistedKernel I' (cTh I I' ν t.fn) m := Set.indicator_of_mem hm _
theorem Phi_Gam (h1 : DegreeInvariance) (st : Step N I I' i) (hd : IsMod I I' ν d) {γ m : AdelicGeneralLinear E N} (hγ : γ ∈ RationalLeviTwoPowerGroup E (N := N) I') (hm : m ∈ AdelicLevi₂ E (N := N) I') :
    Phi h2 G I I' ν t d (γ * m) = Phi h2 G I I' ν t d m := by
  have hg := ent_Gam hγ
  unfold Phi
  rw [kP_mem_of_mem_MA ((AdelicLevi₂ E (N := N) I').mul_mem hg hm), kP_mem_of_mem_MA hm, ker_Gam (sym' st) _ hγ, gq_of_mem_GamM h1 h2 (sym' st) G hγ, hd.mul _ hg _ hm, hd.rat _ hγ, one_mul]
theorem Phi_K (h1 : DegreeInvariance) (st : Step N I I' i) (ht : LeviLevelData I I' J R r B Set.univ t) (hd : IsMod I I' ν d) {k m : AdelicGeneralLinear E N}
    (hk : k ∈ LeviMaximalCompact₃ E (N := N) I') (hm : m ∈ AdelicLevi₂ E (N := N) I') : Phi h2 G I I' ν t d (m * k) = Phi h2 G I I' ν t d m := by
  unfold Phi
  rw [kP_mem_of_mem_MA ((AdelicLevi₂ E (N := N) I').mul_mem hm hk.2), kP_mem_of_mem_MA hm, ker_K st ht hd hk hm, gq_mul_of_mem_KA h1 h2 G m hk.1, hd.mul _ hm _ hk.2, hd.cpt _ hk, mul_one]
theorem ker_bd (hN : 1 ≤ N) (st : Step N I I' i) (ht : LeviLevelData I I' J R r B Set.univ t) (hR : 1 ≤ R) {M : ℝ} (hM : ∀ y ∈ AdelicLevi₂ E (N := N) I', ‖cTh I I' ν t.fn y‖ ≤ M)
    {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I') : ‖leviTwistedKernel I' (cTh I I' ν t.fn) m‖ₑ ≤ ENNReal.ofReal M * cnt I' (cL N E * R) m := by
  classical
  obtain ⟨C', hC', hc⟩ := exists_isCompact_constantTerm_support st ht
  rw [FundamentalDomainFolding.leviKernel_eq_tsum]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  unfold cnt
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ?_
  have hy := twistedConjugate_mem (sym' st) hm q
  by_cases hz : cTh I I' ν t.fn (FundamentalDomainFolding.yy m q) = 0
  · rw [hz]; simp
  · rw [if_pos (constantTerm_ball_of_levH hN st ht hR hc hy hz).2, mul_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM _ hy)
theorem Phi_bd (hN : 1 ≤ N) (st : Step N I I' i) (hdp : ∀ m, 0 < d m) (ht : LeviLevelData I I' J R r B Set.univ t) (hR : 1 ≤ R) {M S : ℝ}
    (hG1 : ∀ y, |G y| ≤ 1) (hGS : ∀ m : AdelicGeneralLinear E N, G (halfPolygonVector h2 m) ≠ 0 → ∀ j, j ≤ N → pol h2 m j ≤ S)
    (hM : ∀ y ∈ AdelicLevi₂ E (N := N) I', ‖cTh I I' ν t.fn y‖ ≤ M) {m : AdelicGeneralLinear E N} (hm : m ∈ AdelicLevi₂ E (N := N) I') :
    ENNReal.ofReal (d m)⁻¹ * ‖Phi h2 G I I' ν t d m‖ₑ ≤ ENNReal.ofReal M * wF h2 I' S (cL N E * R) m := by
  classical
  by_cases hg : gq h2 G I' m = 0
  · simp [Phi, hg]
  obtain ⟨a, b⟩ := ne_zero_and_stdI_of_gq_ne_zero hg
  have hA : StandardAttainsBoundedPolygon h2 I' S m := ⟨b, hGS m a⟩
  unfold wF Phi
  rw [if_pos hA, kP_mem_of_mem_MA hm, enorm_mul, enorm_mul]
  have e1 : ‖((gq h2 G I' m : ℝ) : ℂ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, Complex.norm_real]
    simpa using abs_gq_le_one hG1 m
  have e2 : ‖((d m : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (d m) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hdp m).le]
  have e3 : ENNReal.ofReal (d m)⁻¹ * ENNReal.ofReal (d m) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (hdp m).le), inv_mul_cancel₀ (hdp m).ne', ENNReal.ofReal_one]
  calc ENNReal.ofReal (d m)⁻¹ * (‖((gq h2 G I' m : ℝ) : ℂ)‖ₑ * ‖((d m : ℝ) : ℂ)‖ₑ * ‖leviTwistedKernel I' (cTh I I' ν t.fn) m‖ₑ)
      ≤ ENNReal.ofReal (d m)⁻¹ * (1 * ENNReal.ofReal (d m) * ‖leviTwistedKernel I' (cTh I I' ν t.fn) m‖ₑ) := by
        rw [e2]; gcongr
    _ = ‖leviTwistedKernel I' (cTh I I' ν t.fn) m‖ₑ := by
        rw [one_mul, ← mul_assoc, e3, one_mul]
    _ ≤ _ := ker_bd hN st ht hR hM hm
end
end WeightedUnfolding
end C
end TwistedTraceFormula
end
end
