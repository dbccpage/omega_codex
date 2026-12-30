import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.FinitelyManyTranslates
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.HeckeEigenfunction
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator ComplexConjugate ENNReal Pointwise
open NumberField MeasureTheory Filter LocalHarmonicAnalysis Set
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinAllFieldsLemmas.SquareIntegrableEntryDecay
open scoped ArtinGalois.ArchimedeanStandardDatum
open UnitaryBaseChange UnitaryTraceFormula TwistedTraceFormula TwistedTraceFormula.S TwistedTraceFormula.S.PolynomialHeightBounds₂ SymplecticTransfer EisensteinContinuation.N
open ArtinGaloisProofs.ReproducedFormModerateGrowth (S1t S1_eq' meas_S1')
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ}
variable {d : ArtinGalois.ArchimedeanStandardDatum.LatticeDatumChoices₃ E n} {P : Type} [Fintype P] {G : d.g.H → P → ℂ}
def dl (E : CharactersWithLocalConditions.Fld) [NumberField E] (N a m : ℕ) : ℝ := (Module.finrank ℚ E : ℝ) * a * ((N : ℝ) - a) * N * m
theorem le_add_inv_mul_sq {s l : ℝ} (hl : 0 < l) (hs : 0 ≤ s) : s ≤ l + l⁻¹ * s ^ 2 := by
  rcases le_or_gt s l with h | h
  · have : 0 ≤ l⁻¹ * s ^ 2 := by positivity
    linarith
  · have : s ≤ l⁻¹ * s ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hl]; nlinarith
    linarith
theorem lintegral_unfolding₂ {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul H] {Γ : Subgroup H} [Countable Γ] {μ : Measure H}
    [μ.IsMulLeftInvariant] {D : Set H} (hD : IsFundamentalDomain Γ D μ) {A : Set H} (mA : MeasurableSet A) {W : H → ℝ≥0∞}
    (mW : Measurable W) : ∫⁻ b in A, W b ∂μ = ∫⁻ x in D, ∑' γ : Γ, A.indicator W (γ.1 * x) ∂μ := by
  rw [← lintegral_indicator mA, hD.lintegral_eq_tsum'' _, lintegral_tsum]
  · rfl
  · exact fun γ => ((mW.indicator mA).comp (measurable_const_mul γ.1)).aemeasurable
theorem step1 (hc : ∀ p, Continuous fun a => G a p)
    {U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (hUo : IsOpen U) (hUc : IsCompact U) (U1 : (1 : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) ∈ U)
    (jn : ∀ y ∈ U, ∀ a p, G (a * d.g.j2 y) p = G a p)
    {Kc : Set (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear} {c : ℝ≥0∞} (hK : IsCompact Kc) (ct : c ≠ ⊤)
    (hmean : ∀ a, S1t G a ≤ c * ∫⁻ y in Kc, S1t G (a * d.g.j1 y) ∂d.μG) :
    ∃ (C : ℝ≥0∞) (Ωc : Set d.g.H), C ≠ ⊤ ∧ IsCompact Ωc ∧
      ∀ a, S1t G a ≤ C * ∫⁻ b in (fun b => a⁻¹ * b) ⁻¹' Ωc, S1t G b ∂d.g.μ := by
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
  set v := d.μf U
  have v0 : v ≠ 0 := (hUo.measure_pos d.μf ⟨1, U1⟩).ne'
  have vt : v ≠ ⊤ := hUc.measure_lt_top.ne
  refine ⟨v⁻¹ * (c * r), Ωc, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 v0) (ENNReal.mul_ne_top ct rt), hΩ, fun a => ?_⟩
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
      exact Finset.sum_congr rfl fun p _ => by rw [jn y hy'], setLIntegral_const]
  have hh := hr (fun z => S1t G (a * z)) Kc U gm mK mU
  simp only [inner] at hh
  rw [lintegral_mul_const' _ _ vt, shift d.g.μ hΩ.isClosed.measurableSet a] at hh
  calc S1t G a = v⁻¹ * (v * S1t G a) := by rw [← mul_assoc, ENNReal.inv_mul_cancel v0 vt, one_mul]
    _ ≤ v⁻¹ * (v * (c * ∫⁻ y in Kc, S1t G (a * d.g.j1 y) ∂d.μG)) := by gcongr; exact hmean a
    _ = v⁻¹ * c * ((∫⁻ y in Kc, S1t G (a * d.g.j1 y) ∂d.μG) * v) := by ring
    _ ≤ v⁻¹ * c * (r * ∫⁻ b in (fun b => a⁻¹ * b) ⁻¹' Ωc, S1t G b ∂d.g.μ) := mul_le_mul' le_rfl hh
    _ = _ := by ring
theorem mass {a : ℕ} (ha0 : 0 < a) (ha : a < n + 1) {O : Set d.g.H} (hO : IsCompact O) {W : d.g.H → ℝ≥0∞}
    (mW : Measurable W) (linv : ∀ γ ∈ d.g.Γ, ∀ b, W (γ * b) = W b) (fin : ∫⁻ b in d.g.D, W b ∂d.g.μ ≠ ⊤) :
    Tendsto (fun m : ℕ => ENNReal.ofReal (Real.exp (-dl E (n + 1) a m)) *
      ∫⁻ b in (fun b => (ArtinAllFieldsProofs.P3_11.sA E (n + 1) a m)⁻¹ * b) ⁻¹' O, W b ∂d.g.μ) atTop (𝓝 0) := by
  have := d.hS.lgA
  have : Countable d.g.Γ := d.cnt
  have hO2 : IsCompact (O * O⁻¹) := hO.mul hO.inv
  obtain ⟨C, C0, hC⟩ := card_points_conj_le_exp (Nat.succ_pos n) d.hS (Real.log_pos one_lt_two) ha.le hO2
  let σ : ℕ → d.g.H := fun m => ArtinAllFieldsProofs.P3_11.sA E (n + 1) a m
  let A : ℕ → Set d.g.H := fun m => (fun b => (σ m)⁻¹ * b) ⁻¹' O
  have mA : ∀ m, MeasurableSet (A m) := fun m => measurable_const_mul _ hO.isClosed.measurableSet
  let f : ℕ → d.g.H → ℝ≥0∞ := fun m x => ∑' γ : d.g.Γ, (A m).indicator W (γ.1 * x)
  have ef : ∀ m, ∫⁻ b in A m, W b ∂d.g.μ = ∫⁻ x in d.g.D, f m x ∂d.g.μ := fun m => lintegral_unfolding₂ d.g.hD (mA m) mW
  have mf : ∀ m, Measurable (f m) := fun m =>
    Measurable.tsum fun γ => (mW.indicator (mA m)).comp (measurable_const_mul _)
  have le : ∀ m x, f m x ≤ ENNReal.ofReal (C * Real.exp (dl E (n + 1) a m)) * W x := fun m x => by
    obtain ⟨h1, h2⟩ := hC m
    let Z : Set d.g.Γ := {γ | γ.1 * x ∈ A m}
    have hZ : Z.Finite ∧ (Z.ncard : ℝ) ≤ C * Real.exp (dl E (n + 1) a m) := by
      rcases Z.eq_empty_or_nonempty with z | ⟨γ0, h0⟩
      · rw [z]; simp only [finite_empty, ncard_empty, Nat.cast_zero, true_and]; positivity
      have mp : MapsTo (· * γ0⁻¹) Z {γ : d.g.Γ | (σ m)⁻¹ * γ.1 * σ m ∈ O * O⁻¹} := fun γ h =>
        ⟨_, h, _, Set.inv_mem_inv.2 h0, by simp [mul_assoc]⟩
      have i := (mul_left_injective γ0⁻¹).injOn (s := Z)
      exact ⟨Finite.of_injOn mp i h1, (Nat.cast_le.2 (ncard_le_ncard_of_injOn _ mp i h1)).trans h2⟩
    show ∑' γ : d.g.Γ, _ ≤ _
    rw [tsum_eq_sum (s := hZ.1.toFinset) fun γ hγ => Set.indicator_of_notMem (show γ.1 * x ∉ A m from fun h => hγ (hZ.1.mem_toFinset.2 h)) W]
    refine (Finset.sum_le_card_nsmul _ _ (W x) fun γ _ => (indicator_le_self _ _ _).trans_eq (linv γ.1 γ.2 x)).trans ?_
    rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hZ.1]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hZ.2
  have key := tendsto_lintegral_of_dominated_convergence (μ := d.g.μ.restrict d.g.D)
    (F := fun m x => ENNReal.ofReal (Real.exp (-dl E (n + 1) a m)) * f m x) (f := fun _ => 0)
    (fun x => ENNReal.ofReal C * W x) (fun m => (mf m).const_mul _)
    (fun m => ae_of_all _ fun x => (mul_le_mul' le_rfl (le m x)).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, mul_one]))
    (by rw [lintegral_const_mul _ mW]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin)
    (ae_of_all _ fun x => tendsto_const_nhds.congr' (by
      filter_upwards [evd (Nat.succ_pos n) d.hS (Real.log_pos one_lt_two) ha0 ha hO x] with m hm
      have : f m x = 0 := ENNReal.tsum_eq_zero.2 fun γ => indicator_of_notMem (fun h => hm γ (by
        show (σ m)⁻¹ * γ.1 * x ∈ O
        rw [mul_assoc]; exact h)) _
      rw [this, mul_zero]))
  simp only [lintegral_zero] at key
  refine key.congr fun m => ?_
  rw [lintegral_const_mul _ (mf m), ← ef m]
theorem decay (hc : ∀ p, Continuous fun a => G a p) (linv : ∀ γ ∈ d.g.Γ, ∀ a, G (γ * a) = G a)
    {U : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))} (hUo : IsOpen U) (hUc : IsCompact U) (U1 : (1 : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) ∈ U)
    (jn : ∀ y ∈ U, ∀ a p, G (a * d.g.j2 y) p = G a p)
    (sq : Integrable (fun a => ∑ p, ‖G a p‖ ^ 2) (d.g.μ.restrict d.g.D))
    {α : P → P → (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear → ℂ} (αc : ∀ p q, Continuous (α p q)) (αs : ∀ p q, HasCompactSupport (α p q))
    (hv : ∀ a p, G a p = ∑ q, ∫ z, α p q z * G (a * d.g.j1 z) q ∂d.μG) (p : P) :
    ArtinAllFieldsProofs.P3_11.HasUniformSplitDecay (K := E) (n := n + 1) fun x => G x p := by
  have := d.hS.lgA
  obtain ⟨Kc, c, hK, ct, hm⟩ := ArtinGaloisProofs.ReproducedFormModerateGrowth.mean αc αs hv
  obtain ⟨C, Ωc, Ct, hΩc, hC⟩ := step1 hc hUo hUc U1 jn hK ct hm
  intro a ha0 ha Ω hΩ ε hε
  let O : Set d.g.H := Ω * Ωc
  have hO : IsCompact O := hΩ.mul hΩc
  set W : d.g.H → ℝ≥0∞ := fun b => ENNReal.ofReal (Fintype.card P * ∑ p, ‖G b p‖ ^ 2) with hW
  have mW : Measurable W := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (Finset.measurable_sum _ fun p _ => ((hc p).norm.pow 2).measurable))
  have fin : ∫⁻ b in d.g.D, W b ∂d.g.μ ≠ ⊤ := (sq.const_mul _).lintegral_lt_top.ne
  have T := mass ha0 ha hO mW (fun γ hγ b => by simp only [hW, linv γ hγ b]) fin
  have hOt : d.g.μ O ≠ ⊤ := hO.measure_lt_top.ne
  set Kt := C * (d.g.μ O + 1)
  have Ktt : Kt ≠ ⊤ := ENNReal.mul_ne_top Ct (ENNReal.add_ne_top.2 ⟨hOt, ENNReal.one_ne_top⟩)
  set e := ε / (Kt.toReal + 1) with he
  have e0 : 0 < e := div_pos hε (by positivity)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (T.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 (pow_pos e0 2))))
  refine ⟨m₀, fun m hm' x hx => ?_⟩
  set σ : d.g.H := ArtinAllFieldsProofs.P3_11.sA E (n + 1) a m
  set h := Real.exp (dl E (n + 1) a m / 2) with hh
  have h0 : 0 < h := Real.exp_pos _
  set A : Set d.g.H := (fun b => σ⁻¹ * b) ⁻¹' O
  have sub : (fun b => (σ * x)⁻¹ * b) ⁻¹' Ωc ⊆ A := fun b hb => ⟨x, hx, _, hb, by group⟩
  have mA : MeasurableSet A := measurable_const_mul _ hO.isClosed.measurableSet
  have I1 : ∫⁻ b in A, W b ∂d.g.μ ≤ ENNReal.ofReal (e ^ 2 * h ^ 2) := by
    have := mul_le_mul' (le_refl (ENNReal.ofReal (h ^ 2))) (hm₀ m hm')
    have e1 : h ^ 2 * Real.exp (-dl E (n + 1) a m) = 1 := by
      rw [hh, pow_two, ← Real.exp_add, ← Real.exp_add, add_halves, add_neg_cancel, Real.exp_zero]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), e1, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (by positivity), mul_comm] at this
    exact this
  have I2 : ∫⁻ b in A, S1t G b ∂d.g.μ ≤ ENNReal.ofReal (e * h) * (d.g.μ O + 1) := by
    calc ∫⁻ b in A, S1t G b ∂d.g.μ
        ≤ ∫⁻ b in A, (ENNReal.ofReal (e * h) + ENNReal.ofReal (e * h)⁻¹ * W b) ∂d.g.μ := by
          refine lintegral_mono fun b => ?_
          rw [S1_eq', hW, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((le_add_inv_mul_sq (mul_pos e0 h0) (Finset.sum_nonneg fun p _ => norm_nonneg _)).trans ?_)
          gcongr
          exact sq_sum_le_card_mul_sum_sq
      _ = ENNReal.ofReal (e * h) * d.g.μ O + ENNReal.ofReal (e * h)⁻¹ * ∫⁻ b in A, W b ∂d.g.μ := by
          rw [lintegral_add_left measurable_const, setLIntegral_const, lintegral_const_mul _ mW,
            measure_preimage_mul]
      _ ≤ ENNReal.ofReal (e * h) * d.g.μ O + ENNReal.ofReal (e * h)⁻¹ * ENNReal.ofReal (e ^ 2 * h ^ 2) :=
          add_le_add le_rfl (mul_le_mul' le_rfl I1)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_add, mul_one]
          congr 2
          field_simp
  have b1 : S1t G (σ * x) ≤ ENNReal.ofReal (e * h) * Kt := by
    refine (hC _).trans ((mul_le_mul' le_rfl ((lintegral_mono_set sub).trans I2)).trans (le_of_eq ?_))
    ring
  have b2 : ‖G (σ * x) p‖ ≤ e * h * Kt.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top Ktt) ((ArtinGaloisProofs.ReproducedFormModerateGrowth.enorm_apply_le_entrySum G (σ * x) p).trans b1)
    rwa [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine b2.trans ?_
  show e * h * Kt.toReal ≤ ε * h
  have : e * (Kt.toReal + 1) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith [ENNReal.toReal_nonneg (a := Kt), mul_pos e0 h0]
end ArtinAllFieldsLemmas.SquareIntegrableEntryDecay
