import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WignerLemma
import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.MeanValueInequality
set_option autoImplicit false
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal
open NumberField MeasureTheory Filter LocalHarmonicAnalysis Set
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.ReproducedFormModerateGrowth
open scoped ArtinGalois.ArchimedeanStandardDatum
open UnitaryBaseChange UnitaryTraceFormula TwistedTraceFormula TwistedTraceFormula.S TwistedTraceFormula.S.PolynomialHeightBounds₂ SymplecticTransfer EisensteinContinuation.N
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
def S1t {d : ArtinGalois.ArchimedeanStandardDatum.LatticeDatumChoices₃ E n} {P : Type} [Fintype P] (G : d.g.H → P → ℂ) (a : d.g.H) : ℝ≥0∞ := ∑ p, ‖G a p‖ₑ
theorem enorm_apply_le_entrySum {d : ArtinGalois.ArchimedeanStandardDatum.LatticeDatumChoices₃ E n} {P : Type} [Fintype P] (G : d.g.H → P → ℂ) (a : d.g.H) (p : P) : ‖G a p‖ₑ ≤ S1t G a :=
  Finset.single_le_sum (f := fun q => ‖G a q‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ p)
variable {d : ArtinGalois.ArchimedeanStandardDatum.LatticeDatumChoices₃ E n} {P : Type} [Fintype P] {G : d.g.H → P → ℂ}
theorem S1_eq' (b : d.g.H) : S1t G b = ENNReal.ofReal (∑ p, ‖G b p‖) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  exact Finset.sum_congr rfl fun p _ => (ofReal_norm _).symm
theorem meas_S1' (hc : ∀ p, Continuous fun a => G a p) : Measurable (S1t G) :=
  Finset.measurable_sum _ fun p _ => (hc p).measurable.enorm
theorem mean {α : P → P → (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear → ℂ} (αc : ∀ p q, Continuous (α p q)) (αs : ∀ p q, HasCompactSupport (α p q))
    (hv : ∀ a p, G a p = ∑ q, ∫ z, α p q z * G (a * d.g.j1 z) q ∂d.μG) :
    ∃ (Kc : Set (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear) (c : ℝ≥0∞), IsCompact Kc ∧ c ≠ ⊤ ∧
      ∀ a, S1t G a ≤ c * ∫⁻ y in Kc, S1t G (a * d.g.j1 y) ∂d.μG := by
  have := d.lgH
  choose C hC using fun p q => (αc p q).bounded_above_of_compact_support (αs p q)
  let Kc : Set (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear := ⋃ p, ⋃ q, tsupport (α p q)
  have hK : IsCompact Kc := isCompact_iUnion fun p => isCompact_iUnion fun q => αs p q
  have mK : MeasurableSet Kc := hK.isClosed.measurableSet
  refine ⟨Kc, ∑ p, ∑ q, ENNReal.ofReal (C p q), hK,
    ENNReal.sum_ne_top.2 fun p _ => ENNReal.sum_ne_top.2 fun q _ => ENNReal.ofReal_ne_top, fun a => ?_⟩
  have term : ∀ p q, ‖∫ z, α p q z * G (a * d.g.j1 z) q ∂d.μG‖ₑ ≤
      ENNReal.ofReal (C p q) * ∫⁻ y in Kc, S1t G (a * d.g.j1 y) ∂d.μG := fun p q => by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator mK]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ Kc
    · rw [indicator_of_mem hz, enorm_mul]
      refine mul_le_mul' ?_ (enorm_apply_le_entrySum G _ q)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC p q z)
    · have : α p q z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hz (mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, h⟩⟩)
      simp [this]
  unfold S1t
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.sum_mul, hv a p]
  exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => term p q)
set_option maxHeartbeats 3200000 in
theorem bound (hc : ∀ p, Continuous fun a => G a p) (linv : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a)
    {U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (hUo : IsOpen U) (hUc : IsCompact U) (U1 : (1 : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) ∈ U)
    (jn : ∀ y ∈ U, ∀ a p, ‖G (a * d.g.j2 y) p‖ = ‖G a p‖)
    (sq : Integrable (fun a => ∑ p, ‖G a p‖ ^ 2) (d.g.μ.restrict d.g.D))
    {Kc : Set (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear} {c : ℝ≥0∞} (hK : IsCompact Kc) (ct : c ≠ ⊤)
    (hmean : ∀ a, S1t G a ≤ c * ∫⁻ y in Kc, S1t G (a * d.g.j1 y) ∂d.μG)
    {Ωf : Set (UnitaryConverseTheorem.GLFiniteAdeles E (n + 1))} (hf : IsCompact Ωf) : ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧
      ∀ a : AutomorphicRepresentationsGL.GA E (Fin (n + 1)), a.2 ∈ Ωf → S1t G a ≤ ENNReal.ofReal (C * UnitaryConverseTheorem.hI a ^ k) := by
  have := d.lgF
  have := d.lgH
  have := d.hf
  have := d.hG
  obtain ⟨r, rt, hr⟩ := UnitaryTraceFormula.PolynomialHeightBounds₂.transfer d.μG d.μf d.g.μ d.g.e.symm
  set τ := d.g.e.symm
  have mK : MeasurableSet Kc := hK.isClosed.measurableSet
  have mU : MeasurableSet U := hUo.measurableSet
  set Ωc : Set d.g.H := τ '' (Kc ×ˢ U)
  have hΩ : IsCompact Ωc := (hK.prod hUc).image τ.continuous
  have mΩ : MeasurableSet Ωc := hΩ.isClosed.measurableSet
  obtain ⟨c1, r1, c10, hc1⟩ := UnitaryTraceFormula.PolynomialHeightBounds₂.cnt (Nat.succ_pos n) d.hS (Real.log_pos one_lt_two) hΩ hf
  set Wr : d.g.H → ℝ := fun b => 1 + Fintype.card P * (∑ p, ‖G b p‖ ^ 2) with hWr
  have mq : Measurable fun b : d.g.H => ∑ p, ‖G b p‖ ^ 2 :=
    Finset.measurable_sum _ fun p _ => ((hc p).norm.pow 2).measurable
  have mW : Measurable fun b => ENNReal.ofReal (Wr b) :=
    ENNReal.measurable_ofReal.comp (measurable_const.add (measurable_const.mul mq))
  have hfin : IsFiniteMeasure (d.g.μ.restrict d.g.D) := ⟨by simpa using d.g.vol⟩
  have iW : Integrable Wr (d.g.μ.restrict d.g.D) := (integrable_const 1).add (sq.const_mul _)
  set Rc := ∫⁻ b in d.g.D, ENNReal.ofReal (Wr b) ∂d.g.μ
  have hRc : Rc ≠ ⊤ := iW.lintegral_lt_top.ne
  set v := d.μf U
  have v0 : v ≠ 0 := (hUo.measure_pos d.μf ⟨1, U1⟩).ne'
  have vt : v ≠ ⊤ := hUc.measure_lt_top.ne
  have K0t : v⁻¹ * (c * (r * Rc)) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 v0)
    (ENNReal.mul_ne_top ct (ENNReal.mul_ne_top rt hRc))
  refine ⟨(v⁻¹ * (c * (r * Rc))).toReal * c1, r1, mul_nonneg ENNReal.toReal_nonneg c10, fun a ha => ?_⟩
  have h1 := UnitaryTraceFormula.PolynomialHeightBounds₂.hI_ge a
  set A : Set d.g.H := (fun b => a⁻¹ * b) ⁻¹' Ωc
  have mA : MeasurableSet A := measurable_const_mul _ mΩ
  have gm : Measurable fun z : d.g.H => S1t G (a * z) := (meas_S1' hc).comp (measurable_const_mul _)
  have inner : ∀ x, ∫⁻ y in U, S1t G (a * τ (x, y)) ∂d.μf = S1t G (a * d.g.j1 x) * v := fun x => by
    rw [setLIntegral_congr_fun mU (g := fun _ => S1t G (a * d.g.j1 x)) fun y hy' => by
      have e1 : τ (x, y) = d.g.j1 x * d.g.j2 y := by
        show τ (x, y) = τ (x, 1) * τ (1, y)
        rw [← map_mul]
        simp
      show S1t G (a * τ (x, y)) = _
      rw [e1, ← mul_assoc]
      unfold S1t
      exact Finset.sum_congr rfl fun p _ => by
        rw [← ofReal_norm, ← ofReal_norm, jn y hy'], setLIntegral_const]
  have hh := hr (fun z => S1t G (a * z)) Kc U gm mK mU
  simp only [inner] at hh
  rw [lintegral_mul_const' _ _ vt, shift d.g.μ mΩ a] at hh
  have e3 : ∫⁻ b in A, S1t G b ∂d.g.μ ≤ ENNReal.ofReal (c1 * UnitaryConverseTheorem.hI a ^ r1) * (1 * Rc) := by
    refine UnitaryTraceFormula.PolynomialHeightBounds₂.unfold d.g.hD mA (S1t G) _ mW (fun γ hγ b => ?_) (fun b => ?_) (fun γ hγ b hb => ?_)
    · unfold S1t
      rw [linv γ hγ b]
    · have ee : {γ : d.g.Γ | γ.1 * b ∈ A} = {γ : SimpleTraceFormula.Gam E (n + 1) (Real.log 2) | a⁻¹ * γ.1 * b ∈ Ωc} := by
        ext γ
        show a⁻¹ * (γ.1 * b) ∈ Ωc ↔ a⁻¹ * γ.1 * b ∈ Ωc
        rw [mul_assoc]
      rw [ee]
      obtain ⟨g1, g2⟩ := hc1 a ha b
      refine ⟨g1, ?_⟩
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal g2
    · rw [S1_eq', one_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have := core (fun p => ‖G b p‖) (fun _ => norm_nonneg _) 0 (le_refl (1 : ℝ)) (le_refl (1 : ℝ))
      simpa [hWr] using this
  have step : v * S1t G a ≤ c * (r * (ENNReal.ofReal (c1 * UnitaryConverseTheorem.hI a ^ r1) * (1 * Rc))) := by
    calc v * S1t G a ≤ v * (c * ∫⁻ y in Kc, S1t G (a * d.g.j1 y) ∂d.μG) := by
          gcongr
          exact hmean a
      _ = c * ((∫⁻ y in Kc, S1t G (a * d.g.j1 y) ∂d.μG) * v) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (hh.trans (mul_le_mul' le_rfl e3))
  have fin : S1t G a ≤ (v⁻¹ * (c * (r * Rc))) * ENNReal.ofReal (c1 * UnitaryConverseTheorem.hI a ^ r1) := by
    have : S1t G a = v⁻¹ * (v * S1t G a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel v0 vt, one_mul]
    rw [this]
    refine (mul_le_mul_right step _).trans (le_of_eq ?_)
    ring
  refine fin.trans (le_of_eq ?_)
  have e6 : (v⁻¹ * (c * (r * Rc))) = ENNReal.ofReal (v⁻¹ * (c * (r * Rc))).toReal := (ENNReal.ofReal_toReal K0t).symm
  conv_lhs => rw [e6, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1
  ring
theorem moderateGrowth_of_kernel_reproduces (hc : ∀ p, Continuous fun a => G a p) (linv : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a)
    {U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (hUo : IsOpen U) (hUc : IsCompact U) (U1 : (1 : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) ∈ U)
    (jn : ∀ y ∈ U, ∀ a p, ‖G (a * d.g.j2 y) p‖ = ‖G a p‖)
    (sq : Integrable (fun a => ∑ p, ‖G a p‖ ^ 2) (d.g.μ.restrict d.g.D))
    {α : P → P → (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear → ℂ} (αc : ∀ p q, Continuous (α p q)) (αs : ∀ p q, HasCompactSupport (α p q))
    (hv : ∀ a p, G a p = ∑ q, ∫ z, α p q z * G (a * d.g.j1 z) q ∂d.μG) (p : P) :
    UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (K := E) (n := n + 1) fun a => G a p := by
  obtain ⟨Kc, c, hK, ct, hm⟩ := mean αc αs hv
  intro Ω hΩ
  obtain ⟨C, k, C0, h⟩ := bound hc linv hUo hUc U1 jn sq hK ct hm hΩ
  refine ⟨C, k, fun a ha => ?_⟩
  have e := (enorm_apply_le_entrySum G a p).trans (h a ha)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg C0 (by
    have := UnitaryTraceFormula.PolynomialHeightBounds₂.hI_ge a; positivity))] at e
  rw [Real.rpow_natCast]
  exact e
end ArtinGaloisProofs.ReproducedFormModerateGrowth
