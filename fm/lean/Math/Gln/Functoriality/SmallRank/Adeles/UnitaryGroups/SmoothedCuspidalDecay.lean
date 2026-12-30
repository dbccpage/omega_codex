import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Convolution
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI e_add)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem star_realAdele (x : ℝ) : star (LocalHarmonicAnalysis.FlathNumberField.eA x : AdeleRingProduct E) = LocalHarmonicAnalysis.FlathNumberField.eA x := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
  · simp [LocalHarmonicAnalysis.FlathNumberField.eA]
  · simp only [LocalHarmonicAnalysis.FlathNumberField.eA]
    simp [← Complex.ofReal_exp, Complex.conj_ofReal]
  · simp [LocalHarmonicAnalysis.FlathNumberField.eA]
theorem t_neg (u : UnitaryBorelDatum S) {a : UnitaryLift.UG S} {t : ι → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) (i : ι) :
    t (u.τ i) = -t i := by
  have h := congrFun (congrFun ((mem_unitaryGroup_iff_mul_twistedAdjoint u.hS u.ττ u.S_sq).1 a.2) i) i
  rw [ha, diagonal_mul, one_apply_eq] at h
  have e2 : dl u.τ (diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i) : Matrix ι ι (AdeleRingProduct E)) i i = LocalHarmonicAnalysis.FlathNumberField.eA (t (u.τ i)) := by
    show star _ = _
    rw [diagonal_apply_eq, star_realAdele]
  rw [e2, ← e_add] at h
  have h1 := congrArg Prod.fst h
  simp only [LocalHarmonicAnalysis.FlathNumberField.eA, Prod.fst_one] at h1
  have : Real.exp (t i + t (u.τ i)) = 1 := (algebraMap ℝ (ArchimedeanCompletionProduct E)).injective (by rw [h1, map_one])
  have := Real.exp_eq_one_iff _ |>.1 this
  linarith
theorem cuspDec [LinearOrder ι] (u : UnitaryBorelDatum S) (hI : HasIwasawaDecomposition₂ u) (hH : StHt E ι) (hMs : StMeas u) {μ : Measure (UnitaryLift.UG S)}
    [μ.IsHaarMeasure] {α : UnitaryLift.UG S → ℂ} (hα : α ∈ UnitaryTestFunctions S) : ∃ K2, IsCompact K2 ∧ ∀ Ω c (r M : ℝ), u.IsΩ Ω →
    ∃ C : ℝ, ∀ φ B, 0 ≤ B → Aut φ → LocBd μ K2 B r φ → Cuspidal (ΓU S) u.𝒩 φ → ∀ g t, u.Sieg Ω c g t →
      ‖cv μ α φ g‖ ≤ C * B * Real.exp (-M * ‖t‖) := by
  obtain ⟨ac, as, K2, hK2, H⟩ := d4test (μ := μ) u hI hH hMs hα
  refine ⟨K2, hK2, fun Ω c r M hΩ => ?_⟩
  obtain ⟨r', r'0, H1⟩ := H Ω c r hΩ
  set c' := max c 0
  have c'0 : 0 ≤ c' := le_max_right _ _
  set n : ℝ := (u.n : ℝ)
  have n0 : 0 ≤ n := Nat.cast_nonneg _
  set Mp := max M 0
  have Mp0 : 0 ≤ Mp := le_max_right _ _
  obtain ⟨C, C0, H2⟩ := H1 ((n + 1) * (r' + Mp)) (by positivity)
  set T0 := (n + 1) * (2 * c' + 1) + 2 * c'
  set K0 := (r' + Mp) * (2 * c' + 2 * c' * (n + 1))
  refine ⟨C * (Real.exp K0 + Real.exp (r' * T0 + |M| * T0)), fun φ B B0 hφ hL hcu g t hS => ?_⟩
  obtain ⟨h1, h2⟩ := H2 φ B B0 hφ hL
  have hS' := hS
  obtain ⟨ω, hω, a, k, hk, -, ha, hcone⟩ := hS'
  have hτ := t_neg u ha
  have hc' : ∀ i j, u.wt j < u.wt i → t j - t i ≤ c' := fun i j h => (hcone i j h).trans (le_max_left _ _)
  have T0' : 0 ≤ ‖t‖ := norm_nonneg t
  have CB : 0 ≤ C * B := by positivity
  by_cases hT : ‖t‖ ≤ T0
  · refine (h1 g t hS).trans ?_
    have e : Real.exp (r' * ‖t‖) ≤ Real.exp (r' * T0 + |M| * T0) * Real.exp (-M * ‖t‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hT r'0
      have := mul_le_mul_of_nonneg_left hT (abs_nonneg M)
      have := mul_le_mul_of_nonneg_right (le_abs_self M) T0'
      linarith
    calc C * B * Real.exp (r' * ‖t‖) ≤ C * B * (Real.exp (r' * T0 + |M| * T0) * Real.exp (-M * ‖t‖)) :=
          mul_le_mul_of_nonneg_left e CB
      _ ≤ C * B * ((Real.exp K0 + Real.exp (r' * T0 + |M| * T0)) * Real.exp (-M * ‖t‖)) := by
          gcongr; linarith [Real.exp_pos K0]
      _ = _ := by ring
  · have hT' : T0 < ‖t‖ := not_le.1 hT
    set δ := (‖t‖ - 2 * c') / (n + 1) - 2 * c'
    have np : 0 < n + 1 := by positivity
    have δ1 : 1 ≤ δ := by
      have : (2 * c' + 1) * (n + 1) < ‖t‖ - 2 * c' := by linarith
      have := (lt_div_iff₀ np).2 this
      linarith
    obtain ⟨j, hj1, hj2, hr⟩ : ∃ j, 1 ≤ j ∧ j ≤ u.n ∧ ∀ a b, u.maximalParabolicCocharacter₂ j b < u.maximalParabolicCocharacter₂ j a → δ ≤ t a - t b := by
      by_contra hne
      push_neg at hne
      have hb := root_bd u c'0 (by linarith) hc' hτ hne
      have : ‖t‖ ≤ n * (δ + 2 * c') + 2 * c' :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Real.norm_eq_abs _).le.trans (hb i)
      have e : n * (δ + 2 * c') + 2 * c' = n * ((‖t‖ - 2 * c') / (n + 1)) + 2 * c' := by ring
      have e2 : n * ((‖t‖ - 2 * c') / (n + 1)) < ‖t‖ - 2 * c' := by
        rw [mul_div_assoc', div_lt_iff₀ np]; nlinarith
      linarith
    obtain ⟨ν, D, q⟩ := (hMs.2.2.2.2 (u.maximalParabolicCocharacter₂ j) (tw_parabolicWeight hj2).neg
      (fun a b h => not_lt.1 fun h' => absurd (weight_lt_of_parabolicWeight_lt u j _ _ h') (not_lt.2 h))).1
    have hz : ∫ x in D, cv μ α φ (x.1 * g) ∂ν = 0 := by
      have := integral_convolution_eq_zero_of_integral_eq_zero (μ := μ) ac as hφ.1 q (i := MonoidHom.id _) continuous_id
        (fun x => hcu _ ⟨j, hj1, hj2, rfl⟩ ν D q x) g
      simpa using this
    have k := h2 j ν D hj1 hj2 q g t δ hS hr
    rw [hz, sub_zero] at k
    refine k.trans ?_
    have ex : r' * ‖t‖ - (n + 1) * (r' + Mp) * δ ≤ K0 + -M * ‖t‖ := by
      have e1 : (n + 1) * (r' + Mp) * δ = (r' + Mp) * (‖t‖ - 2 * c') - (n + 1) * (r' + Mp) * (2 * c') := by
        simp only [δ]; field_simp
      have := mul_le_mul_of_nonneg_right (le_max_left M 0) T0'
      rw [e1]; simp only [K0]; nlinarith
    calc C * B * Real.exp (r' * ‖t‖ - (n + 1) * (r' + Mp) * δ) ≤ C * B * (Real.exp K0 * Real.exp (-M * ‖t‖)) := by
          rw [← Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ex) CB
      _ ≤ C * B * ((Real.exp K0 + Real.exp (r' * T0 + |M| * T0)) * Real.exp (-M * ‖t‖)) := by
          gcongr; linarith [Real.exp_pos (r' * T0 + |M| * T0)]
      _ = _ := by ring
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem count (u : UnitaryBorelDatum S) (hH : StHt E ι) (hMs : StMeas u) {K2 : Set (UnitaryLift.UG S)} (hK2 : IsCompact K2) :
    ∃ Cc rr : ℝ, 1 ≤ Cc ∧ 0 ≤ rr ∧ ∀ g x : UnitaryLift.UG S, {γ : ΓU S | g⁻¹ * γ.1 * x ∈ K2}.Finite ∧
      ({γ : ΓU S | g⁻¹ * γ.1 * x ∈ K2}.ncard : ℝ) ≤ Cc * ht g.1 ^ rr := by
  obtain ⟨h1, hm, hc, -, C, r, hC⟩ := hH
  have hK3 : IsCompact ((fun p : UnitaryLift.UG S × UnitaryLift.UG S => p.1 * p.2⁻¹) '' (K2 ×ˢ K2)) :=
    (hK2.prod hK2).image (by fun_prop)
  obtain ⟨R, hR⟩ := hK3.exists_bound_of_continuousOn (f := fun y : UnitaryLift.UG S => ht y.1)
    (hc.comp continuous_subtype_val).continuousOn
  set R' := max R 1
  refine ⟨max 1 (|C| * R' ^ |r|), 2 * |r|, le_max_left _ _, by positivity, fun g x => ?_⟩
  have hg1 := h1 g.1
  by_cases hne : {γ : ΓU S | g⁻¹ * γ.1 * x ∈ K2}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact ⟨Set.finite_empty, by simp only [Set.ncard_empty, Nat.cast_zero]; positivity⟩
  obtain ⟨γ0, hγ0⟩ := hne
  choose e he using fun γ : ΓU S => mem_ΓU.1 γ.2
  set F : ΓU S → GL ι E := fun γ => e γ * (e γ0)⁻¹
  have Finj : Function.Injective F := fun a b h => by
    have : e a = e b := mul_right_cancel h
    exact Subtype.ext (Subtype.ext (by rw [← he a, ← he b, this]))
  have R1 : 1 ≤ R' * ht g.1 ^ 2 := one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ hg1)
  have maps : ∀ γ ∈ {γ : ΓU S | g⁻¹ * γ.1 * x ∈ K2},
      F γ ∈ {η : GL ι E | ht (GeneralLinearGroup.map (φK E) η) ≤ R' * ht g.1 ^ 2} := fun γ hγ => by
    have e1 : GeneralLinearGroup.map (φK E) (F γ) = (g * ((g⁻¹ * γ.1 * x) * (g⁻¹ * γ0.1 * x)⁻¹) * g⁻¹).1 := by
      simp only [F, map_mul, map_inv, he]; simp [mul_assoc]
    show ht _ ≤ _
    rw [e1]
    have b : ht ((g⁻¹ * γ.1 * x) * (g⁻¹ * γ0.1 * x)⁻¹).1 ≤ R' :=
      (Real.le_norm_self _).trans ((hR _ ⟨(g⁻¹ * γ.1 * x, g⁻¹ * γ0.1 * x),
        ⟨(show g⁻¹ * γ.1 * x ∈ K2 from hγ), (show g⁻¹ * γ0.1 * x ∈ K2 from hγ0)⟩, rfl⟩).trans (le_max_left _ _))
    have := hMs.1 g
    calc ht (g * ((g⁻¹ * γ.1 * x) * (g⁻¹ * γ0.1 * x)⁻¹) * g⁻¹).1
        ≤ ht (g * ((g⁻¹ * γ.1 * x) * (g⁻¹ * γ0.1 * x)⁻¹)).1 * ht (g⁻¹).1 := hm _ _
      _ ≤ ht g.1 * ht ((g⁻¹ * γ.1 * x) * (g⁻¹ * γ0.1 * x)⁻¹).1 * ht (g⁻¹).1 :=
          mul_le_mul_of_nonneg_right (hm _ _) (by linarith [h1 (g⁻¹).1])
      _ ≤ ht g.1 * R' * ht g.1 := by
          rw [show (g⁻¹).1 = g.1⁻¹ from rfl, this]
          gcongr
      _ = _ := by ring
  obtain ⟨hfin, hcard⟩ := hC _ R1
  refine ⟨(hfin.preimage Finj.injOn).subset fun γ hγ => maps γ hγ, ?_⟩
  have c1 := Set.ncard_le_ncard_of_injOn F maps Finj.injOn hfin
  refine (Nat.cast_le.2 c1).trans (hcard.trans ?_)
  have a1 : C * (R' * ht g.1 ^ 2) ^ r ≤ |C| * (R' * ht g.1 ^ 2) ^ |r| :=
    mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le R1 (le_abs_self _)) (by positivity) (abs_nonneg _)
  refine a1.trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
    show ((2 : ℕ) : ℝ) * |r| = 2 * |r| by norm_num, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem lintegral_sq_translate_le_height {μ : Measure (UnitaryLift.UG S)} [μ.IsHaarMeasure] {D : Set (UnitaryLift.UG S)} (hD : IsSubgroupFundamentalDomain (ΓU S) D μ)
    {Ω : Set (UnitaryLift.UG S)} (hΩ : IsCompact Ω) {φ : UnitaryLift.UG S → ℂ} (hφ : Aut φ) {Cc rr : ℝ}
    (h : ∀ g x : UnitaryLift.UG S, {γ : ΓU S | g⁻¹ * γ.1 * x ∈ Ω}.Finite ∧
      ({γ : ΓU S | g⁻¹ * γ.1 * x ∈ Ω}.ncard : ℝ) ≤ Cc * ht g.1 ^ rr) (g : UnitaryLift.UG S) :
    ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (Cc * ht g.1 ^ rr) * ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ := by
  have hD' : IsFundamentalDomain (ΓU S) D μ := hD
  haveI : SMulInvariantMeasure (ΓU S) (UnitaryLift.UG S) μ := ⟨fun c s hs => measure_preimage_mul μ c.1 s⟩
  have hm : Measurable fun x => ‖φ x‖ₑ ^ 2 := hφ.1.measurable.enorm.pow_const 2
  have hS : MeasurableSet ((g⁻¹ * ·) ⁻¹' Ω) := hΩ.measurableSet.preimage (measurable_const_mul _)
  have e0 : ∫⁻ x in Ω, ‖φ (g * x)‖ₑ ^ 2 ∂μ = ∫⁻ x, ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) x ∂μ := by
    rw [← lintegral_indicator hΩ.measurableSet, ← lintegral_mul_left_eq_self (((g⁻¹ * ·) ⁻¹' Ω).indicator _) g]
    exact lintegral_congr fun x => by by_cases hx : x ∈ Ω <;> simp [hx]
  rw [e0, hD'.lintegral_eq_tsum'', ← lintegral_tsum, ← lintegral_const_mul' _ _ (by simp)]
  · refine lintegral_mono fun x => ?_
    have e : ∀ γ : ΓU S, ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) (γ • x) =
        {γ : ΓU S | g⁻¹ * γ.1 * x ∈ Ω}.indicator (fun _ => ‖φ x‖ₑ ^ 2) γ := fun γ => by
      show ((g⁻¹ * ·) ⁻¹' Ω).indicator (fun x => ‖φ x‖ₑ ^ 2) (γ.1 * x) = _
      by_cases hx : g⁻¹ * (γ.1 * x) ∈ Ω <;> simp [hx, mul_assoc, hφ.2 _ γ.2]
    simp only [e]
    rw [← tsum_subtype, ENNReal.tsum_set_const]
    refine mul_le_mul_left ?_ _
    rw [← (h g x).1.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (h g x).2
  · exact fun γ => ((hm.indicator hS).comp (measurable_const_mul γ.1)).aemeasurable
theorem l2U (u : UnitaryBorelDatum S) (hH : StHt E ι) (hMs : StMeas u) {μ : Measure (UnitaryLift.UG S)} [μ.IsHaarMeasure]
    {D : Set (UnitaryLift.UG S)} (hD : IsSubgroupFundamentalDomain (ΓU S) D μ) {K2 : Set (UnitaryLift.UG S)} (hK2 : IsCompact K2) :
    ∃ C r : ℝ, 0 ≤ C ∧ ∀ φ, Aut φ → MemLp φ 2 (μ.restrict D) →
      LocBd μ K2 (C * (eLpNorm φ 2 (μ.restrict D)).toReal) r φ := by
  obtain ⟨Cc, rr, Cc1, rr0, hcnt⟩ := count u hH hMs hK2
  set m := (μ K2).toReal
  refine ⟨Cc * m ^ (1 / 2 : ℝ), rr, by positivity, fun φ hφ h2 g => ?_⟩
  have k := lintegral_sq_translate_le_height hD hK2 hφ hcnt g
  have hf : AEMeasurable (fun x => ‖φ (g * x)‖ₑ) (μ.restrict K2) :=
    (hφ.1.comp (continuous_const_mul g)).measurable.enorm.aemeasurable
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict K2) Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, one_mul] at H
  have eN : eLpNorm φ 2 (μ.restrict D) = (∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp [ENNReal.rpow_two]
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
  have hN : eLpNorm φ 2 (μ.restrict D) ≠ ⊤ := h2.eLpNorm_lt_top.ne
  have hX1 : 1 ≤ Cc * ht g.1 ^ rr := one_le_mul_of_one_le_of_one_le Cc1 (Real.one_le_rpow (hH.1 g.1) rr0)
  have hm : μ K2 = ENNReal.ofReal m := (ENNReal.ofReal_toReal hK2.measure_lt_top.ne).symm
  calc ∫⁻ x in K2, ‖φ (g * x)‖ₑ ∂μ ≤ (∫⁻ x in K2, ‖φ (g * x)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) * μ K2 ^ (1 / 2 : ℝ) := H
    _ ≤ (ENNReal.ofReal (Cc * ht g.1 ^ rr) * ∫⁻ x in D, ‖φ x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ K2 ^ (1 / 2 : ℝ) := by
        gcongr
        simpa [ENNReal.rpow_two] using k
    _ = ENNReal.ofReal ((Cc * ht g.1 ^ rr) ^ (1 / 2 : ℝ)) * eLpNorm φ 2 (μ.restrict D) *
          ENNReal.ofReal (m ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), eN, hm,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
    _ ≤ ENNReal.ofReal (Cc * ht g.1 ^ rr) * ENNReal.ofReal (eLpNorm φ 2 (μ.restrict D)).toReal *
          ENNReal.ofReal (m ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_toReal hN]
        gcongr
        calc (Cc * ht g.1 ^ rr) ^ (1 / 2 : ℝ) ≤ (Cc * ht g.1 ^ rr) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = _ := Real.rpow_one _
    _ = ENNReal.ofReal (Cc * m ^ (1 / 2 : ℝ) * (eLpNorm φ 2 (μ.restrict D)).toReal * ht g.1 ^ rr) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryCuspidalDecay
open SymplecticTransfer UnitaryLift LocalHarmonicAnalysis.CuspFormDecay EisensteinContinuation.K
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ aT matL pF pI nhds_L exists_J adK exists_chi)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  {S : Matrix ι ι (AdeleRingProduct E)}
theorem exists_bump_testFunction {U : Set (UnitaryLift.UG S)} (hU : U ∈ 𝓝 1) : ∃ a : UnitaryLift.UG S → ℝ, Continuous a ∧ HasCompactSupport a ∧
    (∀ x, 0 ≤ a x) ∧ a 1 ≠ 0 ∧ (∀ x, a x ≠ 0 → x ∈ U) ∧ ∀ c : ℝ, (fun g => ((c * a g : ℝ) : ℂ)) ∈ UnitaryTestFunctions S := by
  obtain ⟨χ, -⟩ := exists_chi (K := E) (ι := ι)
  obtain ⟨W, hW, W1⟩ := exists_compact_mem_nhds (1 : UnitaryLift.UG S)
  obtain ⟨V', hV', hVU⟩ := (mem_nhds_subtype _ _ _).1 (inter_mem hU W1)
  obtain ⟨U', hU', hUV⟩ := mem_comap.1 (nhds_L hV')
  obtain ⟨U1, h1, U2, h2, e1⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨J, Jo, hJ⟩ := exists_J (D := adK χ) h2
  obtain ⟨f, f1, -, f3, f4, f5⟩ := exists_contDiff_tsupport_subset (n := ⊤) h1
  have Jc : IsClopen (J : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := ⟨J.isClosed_of_isOpen Jo, Jo⟩
  set b : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℝ := (J : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).indicator 1
  have b01 : ∀ h, b h = 0 ∨ b h = 1 := fun h => by by_cases e : h ∈ J <;> simp [b, e]
  have sub : ∀ x : UnitaryLift.UG S, f (matL x.1) * b (pF x.1) ≠ 0 → x ∈ U ∩ W := fun x hx =>
    hVU (hUV (e1 ⟨f1 (subset_tsupport _ (left_ne_zero_of_mul hx)),
      hJ (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hx))⟩))
  have bc : Continuous b := Jc.continuous_indicator continuous_const
  have hb : IsLocallyConstant fun h => (b h : ℂ) := (IsLocallyConstant.iff_exists_open _).2 fun x => by
    by_cases e : x ∈ J
    · exact ⟨J, Jo, e, fun y hy => by simp [b, e, hy]⟩
    · exact ⟨(J : Set _)ᶜ, Jc.isClosed.isOpen_compl, e, fun y hy => by
        simp [b, e, show y ∉ (J : Set _) from hy]⟩
  refine ⟨fun g => f (matL g.1) * b (pF g.1), (f3.continuous.comp continuous_archimedeanMatrix).mul (bc.comp continuous_finiteProjection),
    HasCompactSupport.intro hW fun x hx => not_not.1 fun h => hx (sub x h).2,
    fun x => mul_nonneg (f4 ⟨_, rfl⟩).1 (by rcases b01 (pF x.1) with h | h <;> simp [h]), by simp [f5, b],
    fun x hx => (sub x hx).1, fun c => Submodule.subset_span ⟨HasCompactSupport.intro hW fun x hx => by
      have : f (matL x.1) * b (pF x.1) = 0 := not_not.1 fun h => hx (sub x h).2
      simp [this], fun X => ((c * f X : ℝ) : ℂ), fun h => (b h : ℂ),
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul f3), hb, fun g => by push_cast; ring⟩⟩
theorem approxU {μ : Measure (UnitaryLift.UG S)} [μ.IsHaarMeasure] {U : Set (UnitaryLift.UG S)} (hU : U ∈ 𝓝 1) :
    ∃ α : UnitaryLift.UG S → ℝ, (fun g => (α g : ℂ)) ∈ UnitaryTestFunctions S ∧ Continuous α ∧ HasCompactSupport α ∧
      Function.support α ⊆ U ∧ (∀ x, 0 ≤ α x) ∧ ∫ x, α x ∂μ = 1 := by
  obtain ⟨a, ac, as, a0, a1, aU, aT'⟩ := exists_bump_testFunction hU
  have cp : 0 < ∫ x, a x ∂μ := ac.integral_pos_of_hasCompactSupport_nonneg_nonzero as a0 a1
  refine ⟨fun x => (∫ x, a x ∂μ)⁻¹ * a x, aT' _, continuous_const.mul ac, as.mul_left, fun x hx =>
    aU x (right_ne_zero_of_mul hx), fun x => mul_nonneg (inv_pos.2 cp).le (a0 x), ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ cp.ne']
end UnitaryWhittaker.UnitaryCuspidalDecay
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryHeckeSmoothing
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ matL pF)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem ht_bdd (hH : StHt E (EvenUnitaryIndex n)) (g : AdelicUnitaryNN E n) : BddBelow (Set.range fun γ : ΓH E n => ht (γ.1 * g).1) :=
  ⟨1, by rintro _ ⟨γ, rfl⟩; exact hH.1 _⟩
theorem nrm_le (hH : StHt E (EvenUnitaryIndex n)) (g : AdelicUnitaryNN E n) (γ : ΓH E n) : unitaryQuotientHeight g ≤ ht (γ.1 * g).1 :=
  ciInf_le (ht_bdd hH g) γ
theorem nrm_ge (hH : StHt E (EvenUnitaryIndex n)) (g : AdelicUnitaryNN E n) : 1 ≤ unitaryQuotientHeight g := le_ciInf fun γ => hH.1 _
theorem exists_ht (hH : StHt E (EvenUnitaryIndex n)) (g : AdelicUnitaryNN E n) : ∃ δ : ΓH E n, ht (δ.1 * g).1 < unitaryQuotientHeight g + 1 :=
  exists_lt_of_ciInf_lt (lt_add_one _)
theorem ht_cont (hH : StHt E (EvenUnitaryIndex n)) : Continuous fun g : AdelicUnitaryNN E n => ht g.1 :=
  hH.2.2.1.comp continuous_subtype_val
theorem ht_cpt (hH : StHt E (EvenUnitaryIndex n)) {K : Set (AdelicUnitaryNN E n)} (hK : IsCompact K) : ∃ T, 1 ≤ T ∧ ∀ y ∈ K, ht y.1 ≤ T := by
  obtain ⟨T, hT⟩ := (hK.image (ht_cont hH)).bddAbove
  exact ⟨max 1 T, le_max_left _ _, fun y hy => (hT ⟨y, hy, rfl⟩).trans (le_max_right _ _)⟩
theorem ncard_rational_points_le (hH : StHt E (EvenUnitaryIndex n)) (hM : StMeas (unitaryDatumH E n)) {K : Set (AdelicUnitaryNN E n)} (hK : IsCompact K) :
    ∃ B r : ℝ, ∀ g x, {γ : ΓH E n | g⁻¹ * (γ.1 * x) ∈ K}.Finite ∧
    ({γ : ΓH E n | g⁻¹ * (γ.1 * x) ∈ K}.ncard : ℝ) ≤ B * unitaryQuotientHeight g ^ r := by
  classical
  obtain ⟨h1, h2, h3, h4, C, r0, h5⟩ := hH
  have hH : StHt E (EvenUnitaryIndex n) := ⟨h1, h2, h3, h4, C, r0, h5⟩
  obtain ⟨T, T1, hT⟩ := ht_cpt hH hK
  have hinv : ∀ g : AdelicUnitaryNN E n, ht g⁻¹.1 = ht g.1 := fun g => hM.1 g
  have hmul : ∀ a b : AdelicUnitaryNN E n, ht (a * b).1 ≤ ht a.1 * ht b.1 := fun a b => h2 a.1 b.1
  have hpos : ∀ a : AdelicUnitaryNN E n, 0 ≤ ht a.1 := fun a => zero_le_one.trans (h1 _)
  refine ⟨|C| * (2 * T) ^ (2 * |r0|), 2 * |r0|, fun g x => ?_⟩
  have N1 := nrm_ge hH g
  obtain ⟨δ, hδ⟩ := exists_ht hH g
  have hδ' : ht (δ.1 * g).1 ≤ 2 * unitaryQuotientHeight g := by linarith
  obtain ⟨R, hR⟩ : ∃ R, R = (2 * unitaryQuotientHeight g * T) ^ 2 := ⟨_, rfl⟩
  have R1 : 1 ≤ R := by
    rw [hR]; exact one_le_pow₀ (by nlinarith)
  obtain ⟨f5, f6⟩ := h5 R R1
  set A := {γ : ΓH E n | g⁻¹ * (γ.1 * x) ∈ K} with hA
  have rhs0 : 0 ≤ |C| * (2 * T) ^ (2 * |r0|) * unitaryQuotientHeight g ^ (2 * |r0|) := by
    have : 0 < unitaryQuotientHeight g := by linarith
    positivity
  rcases A.eq_empty_or_nonempty with e | ⟨γ0, hγ0⟩
  · rw [e]; simpa using rhs0
  have hc : ∀ γ : ΓH E n, ∃ γ' : GL (EvenUnitaryIndex n) E, GeneralLinearGroup.map (φK E) γ' = (δ * γ * γ0⁻¹ * δ⁻¹).1.1 :=
    fun γ => mem_ΓU.1 (δ * γ * γ0⁻¹ * δ⁻¹).2
  choose P hP using hc
  have Pinj : Function.Injective P := fun a b e => by
    have : (δ * a * γ0⁻¹ * δ⁻¹).1.1 = (δ * b * γ0⁻¹ * δ⁻¹).1.1 := by rw [← hP, ← hP, e]
    have := Subtype.ext (Subtype.ext this)
    simpa using this
  have sub : Set.MapsTo P A {γ | ht (GeneralLinearGroup.map (φK E) γ) ≤ R} := fun γ hγ => by
    have e : (δ * γ * γ0⁻¹ * δ⁻¹).1 = (δ.1 * g) * ((g⁻¹ * (γ.1 * x)) * (g⁻¹ * (γ0.1 * x))⁻¹) * (δ.1 * g)⁻¹ := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
    show ht (GeneralLinearGroup.map (φK E) (P γ)) ≤ R
    rw [hP]
    show ht (δ * γ * γ0⁻¹ * δ⁻¹).1.1 ≤ R
    rw [e]
    have a1 := hT _ hγ
    have a2 := hT _ hγ0
    have a3 := hinv (g⁻¹ * (γ0.1 * x))
    have a4 := hinv (δ.1 * g)
    have b1 := hmul ((δ.1 * g) * ((g⁻¹ * (γ.1 * x)) * (g⁻¹ * (γ0.1 * x))⁻¹)) (δ.1 * g)⁻¹
    have b2 := hmul (δ.1 * g) ((g⁻¹ * (γ.1 * x)) * (g⁻¹ * (γ0.1 * x))⁻¹)
    have b3 := hmul (g⁻¹ * (γ.1 * x)) (g⁻¹ * (γ0.1 * x))⁻¹
    have c1 : ht ((g⁻¹ * (γ.1 * x)) * (g⁻¹ * (γ0.1 * x))⁻¹).1 ≤ T * T :=
      b3.trans (mul_le_mul a1 (a3.trans_le a2) (hpos _) (by linarith))
    have c2 := b2.trans (mul_le_mul hδ' c1 (hpos _) (by linarith))
    have c3 := b1.trans (mul_le_mul c2 (a4.trans_le hδ') (hpos _) (by nlinarith))
    refine c3.trans (le_of_eq ?_)
    rw [hR]; ring
  refine ⟨Set.Finite.of_injOn sub Pinj.injOn f5, ?_⟩
  have i1 : (A.ncard : ℝ) ≤ _ := Nat.cast_le.2 (Set.ncard_le_ncard_of_injOn P sub Pinj.injOn f5)
  refine i1.trans (f6.trans ?_)
  have p : 0 < unitaryQuotientHeight g := by linarith
  have e1 : R ^ r0 ≤ R ^ |r0| := Real.rpow_le_rpow_of_exponent_le R1 (le_abs_self _)
  have e2 : R ^ |r0| = (2 * T) ^ (2 * |r0|) * unitaryQuotientHeight g ^ (2 * |r0|) := by
    rw [← Real.mul_rpow (by positivity) p.le, Real.rpow_mul (by positivity), hR, Real.rpow_two]
    congr 1; ring
  calc C * R ^ r0 ≤ |C| * R ^ |r0| := mul_le_mul (le_abs_self _) e1 (by positivity) (abs_nonneg _)
    _ = _ := by rw [e2, mul_assoc]
theorem nd (hH : StHt E (EvenUnitaryIndex n)) (hM : StMeas (unitaryDatumH E n)) : IsQuotientNormFunction (ΓH E n) (unitaryQuotientHeight (E := E) (n := n)) where
  meas := Measurable.iInf fun γ => (hH.2.2.1.comp (continuous_subtype_val.comp
    (continuous_const.mul continuous_id))).measurable
  ge := nrm_ge hH
  inv γ hγ g := by
    show ⨅ γ' : ΓH E n, ht (γ'.1 * (γ * g)).1 = ⨅ γ' : ΓH E n, ht (γ'.1 * g).1
    exact (Equiv.mulRight (⟨γ, hγ⟩ : ΓH E n)).iInf_congr fun γ' => by
      simp only [Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc]
  mul K hK := by
    obtain ⟨c, c1, hc⟩ := ht_cpt hH hK
    have c0 : 0 < c := by linarith
    refine ⟨c, c1, fun g y hy => ?_⟩
    rw [← div_le_iff₀' c0]
    refine le_ciInf fun γ => ?_
    rw [div_le_iff₀' c0]
    refine (nrm_le hH _ γ).trans ?_
    rw [← mul_assoc]
    refine (hH.2.1 _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hc y hy) (zero_le_one.trans (hH.1 _))
  count K hK := ncard_rational_points_le hH hM hK
  cpt R := by
    have emb : IsClosedEmbedding (Subtype.val : AdelicUnitaryNN E n → GL (EvenUnitaryIndex n) (AdeleRingProduct E)) :=
      (isClosed_unitaryGroup _).isClosedEmbedding_subtypeVal
    refine ⟨_, emb.isCompact_preimage (hH.2.2.2.1 (R + 1)), fun g hg => ?_⟩
    obtain ⟨δ, hδ⟩ := exists_ht hH g
    refine ⟨δ.1, δ.2, ?_⟩
    have e := hM.1 (δ.1 * g)
    have : ht (δ.1 * g).1 ≤ R + 1 := by linarith
    exact ⟨this, by rw [show ((δ.1 * g).1)⁻¹ = ((δ.1 * g)⁻¹).1 from rfl] ; exact (e.trans_le this)⟩
theorem test_mem {α : AdelicUnitaryNN E n → ℂ} (h : α ∈ UnitaryTestFunctions (EvenFormMatrix n (AdeleRingProduct E))) : Continuous α ∧ HasCompactSupport α := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨hs, a, b, ha, hb, e⟩ := h
    refine ⟨?_, hs⟩
    rw [funext e]
    have cm : Continuous (matL : GL (EvenUnitaryIndex n) (AdeleRingProduct E) → _) :=
      continuous_pi fun i => continuous_pi fun j => (gl_entry_cont i j).fst
    exact (ha.continuous.comp (cm.comp continuous_subtype_val)).mul
      (hb.continuous.comp ((glMap_cont continuous_snd).comp continuous_subtype_val))
  | zero => exact ⟨continuous_zero, HasCompactSupport.zero⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, a.2.add b.2⟩
  | smul c _ _ a => exact ⟨a.1.const_smul c, a.2.smul_left (f := fun _ => c)⟩
theorem H_low (hs : SiegelHeightProperties E n) (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) {Ks : Set (AdelicUnitaryNN E n)} (hKs : IsCompact Ks) :
    ∃ c, ∀ x, ∀ y ∈ Ks, Real.log (hH x) - c ≤ Real.log (hH (x * y)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := hs
  obtain ⟨c0, hc0⟩ := ((hK.mul hKs).image (h1.log fun g => (h2 g).ne')).bddBelow
  refine ⟨-c0, fun x y hy => ?_⟩
  obtain ⟨a, u, hu, k, hk, rfl⟩ := h3 x
  have e1 : hH (mA a * u * k) = adL a := by
    rw [h4 a u hu]
    have := h5 1 k hk
    rw [one_mul] at this
    rw [this, h6, mul_one]
  have p : 0 < adL a := e1 ▸ h2 _
  have e2 : hH (mA a * u * k * y) = adL a * hH (k * y) := by rw [mul_assoc _ k y, h4 a u hu]
  rw [e1, e2, Real.log_mul p.ne' (h2 _).ne']
  have : c0 ≤ Real.log (hH (k * y)) := hc0 ⟨k * y, ⟨k, hk, y, hy, rfl⟩, rfl⟩
  linarith
end UnitaryWhittaker.UnitaryHeckeSmoothing
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryHeckeSmoothing
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ matL pF mL)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
@[instance_reducible] def linearOrderIndexH (n : ℕ) : LinearOrder (EvenUnitaryIndex n) := LinearOrder.lift' (Fintype.equivFin (EvenUnitaryIndex n)) (Fintype.equivFin _).injective
abbrev ArchimedeanMatrixH (E : Type) [Field E] [NumberField E] (n : ℕ) := EvenUnitaryIndex n → EvenUnitaryIndex n → ArchimedeanCompletionProduct E
theorem archimedeanMatrix_mul (g g' : GL (EvenUnitaryIndex n) (AdeleRingProduct E)) : matL (g * g') = mL (matL g) (matL g') := by
  let := linearOrderIndexH n
  exact LocalHarmonicAnalysis.FlathNumberField.archimedeanMatrix_mul₂ g g'
abbrev FiniteAdelicGeneralLinear (E : Type) [Field E] [NumberField E] (n : ℕ) := GL (EvenUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
def B0 (f : ArchimedeanMatrixH E n → ℝ) (J : Subgroup (FiniteAdelicGeneralLinear E n)) (g : AdelicUnitaryNN E n) : ℝ :=
  f (matL g.1) * (J : Set (FiniteAdelicGeneralLinear E n)).indicator 1 (pF g.1)
theorem ind_mul {J : Subgroup (FiniteAdelicGeneralLinear E n)} (x : FiniteAdelicGeneralLinear E n) {j} (hj : j ∈ J) :
    (J : Set (FiniteAdelicGeneralLinear E n)).indicator (1 : FiniteAdelicGeneralLinear E n → ℝ) (x * j) = (J : Set (FiniteAdelicGeneralLinear E n)).indicator 1 x := by
  by_cases hx : x ∈ J
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (J.mul_mem hx hj)]; rfl
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h => hx ((J.mul_mem_cancel_right hj).1 h)]
theorem contDiff_archimedeanMatrix_mul : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : ArchimedeanMatrixH E n × ArchimedeanMatrixH E n => mL q.1 q.2 := by
  have : (fun q : ArchimedeanMatrixH E n × ArchimedeanMatrixH E n => mL q.1 q.2) = fun q i j => ∑ l, q.1 i l * q.2 l j :=
    funext fun q => funext fun i => funext fun j => Matrix.mul_apply
  rw [this]
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ContDiff.sum fun l _ => ContDiff.mul ?_ ?_
  · exact contDiff_apply_apply ℝ (ArchimedeanCompletionProduct E) i l |>.comp contDiff_fst
  · exact contDiff_apply_apply ℝ (ArchimedeanCompletionProduct E) l j |>.comp contDiff_snd
variable [CompactSpace (AdelicMaximalCompactH E n)] (ν : Measure (AdelicMaximalCompactH E n)) [ν.IsHaarMeasure]
theorem eH_mem_TestU {f : ArchimedeanMatrixH E n → ℝ} (sf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) {J : Subgroup (FiniteAdelicGeneralLinear E n)}
    (Jo : IsOpen (J : Set (FiniteAdelicGeneralLinear E n))) (c0 : Continuous fun g => (B0 f J g : ℂ))
    (s0 : HasCompactSupport fun g => (B0 f J g : ℂ)) {e : AdelicUnitaryNN E n → ℂ} (ce : Continuous e) :
    eH ν e (fun y => (B0 f J y : ℂ)) ∈ UnitaryTestFunctions (EvenFormMatrix n (AdeleRingProduct E)) := by
  classical
  obtain ⟨h, hh⟩ : ∃ h, h = eH ν e fun y => (B0 f J y : ℂ) := ⟨_, rfl⟩
  rw [← hh]
  have ch : Continuous h := hh ▸ continuous_eH ν ce c0
  have sh : HasCompactSupport h := hh ▸ hasCompactSupport_eH ν s0
  have cpf : Continuous fun g : AdelicUnitaryNN E n => (pF g.1 : FiniteAdelicGeneralLinear E n) :=
    (glMap_cont (f := RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) continuous_snd).comp continuous_subtype_val
  let ψ : AdelicUnitaryNN E n → FiniteAdelicGeneralLinear E n ⧸ J := fun g => QuotientGroup.mk (pF g.1)
  have hψ : ∀ g, {g' | ψ g' = ψ g} ∈ 𝓝 g := fun g => by
    have : (fun g' : AdelicUnitaryNN E n => (pF g.1)⁻¹ * pF g'.1) ⁻¹' (J : Set (FiniteAdelicGeneralLinear E n)) ∈ 𝓝 g :=
      (Jo.preimage (continuous_const.mul cpf)).mem_nhds (by simp [J.one_mem])
    filter_upwards [this] with g' hg'
    exact (QuotientGroup.eq.2 hg').symm
  obtain ⟨t, -, ht⟩ := (show IsCompact (tsupport h) from sh).elim_nhds_subcover (fun g => {g' | ψ g' = ψ g})
    fun g _ => hψ g
  have e1 : h = ∑ c ∈ t.image ψ, fun g => if ψ g = c then h g else 0 := funext fun g => by
    rw [Finset.sum_apply]
    by_cases hg : g ∈ tsupport h
    · obtain ⟨g0, g0t, e⟩ := Set.mem_iUnion₂.1 (ht hg)
      rw [Finset.sum_ite_eq (t.image ψ) (ψ g) fun _ => h g, if_pos (Finset.mem_image.2 ⟨g0, g0t, Eq.symm e⟩)]
    · simp [image_eq_zero_of_notMem_tsupport hg]
  rw [e1]
  refine sum_mem fun c _ => Submodule.subset_span ?_
  obtain ⟨y, hy⟩ : ∃ y : FiniteAdelicGeneralLinear E n, (QuotientGroup.mk y : FiniteAdelicGeneralLinear E n ⧸ J) = c := ⟨_, QuotientGroup.out_eq' c⟩
  let χ : AdelicMaximalCompactH E n → ℝ := fun k => (J : Set (FiniteAdelicGeneralLinear E n)).indicator 1 ((pF k.1.1)⁻¹ * y)
  have cχ : Continuous χ := (IsClopen.continuous_indicator ⟨J.isClosed_of_isOpen Jo, Jo⟩ continuous_const).comp
    (((cpf.comp continuous_subtype_val).inv).mul continuous_const)
  have cm : Continuous (matL : GL (EvenUnitaryIndex n) (AdeleRingProduct E) → _) :=
    continuous_pi fun i => continuous_pi fun j => (gl_entry_cont i j).fst
  have cp : Continuous fun k : AdelicMaximalCompactH E n => ((e k.1 * χ k, matL (k.1⁻¹).1) : ℂ × ArchimedeanMatrixH E n) :=
    ((ce.comp continuous_subtype_val).mul (Complex.continuous_ofReal.comp cχ)).prodMk
      (cm.comp (continuous_subtype_val.comp (continuous_subtype_val.inv)))
  have sm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun q : (ℂ × ArchimedeanMatrixH E n) × ArchimedeanMatrixH E n =>
      q.1.1 * (f (mL q.1.2 q.2) : ℂ) :=
    (contDiff_fst.comp contDiff_fst).mul (Complex.ofRealCLM.contDiff.comp (sf.comp
      (contDiff_archimedeanMatrix_mul.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))))
  refine ⟨HasCompactSupport.intro sh fun g hg => by simp [image_eq_zero_of_notMem_tsupport hg],
    fun M => ∫ k, (e k.1 * χ k) * (f (mL (matL (k.1⁻¹).1) M) : ℂ) ∂ν,
    fun x => if (QuotientGroup.mk x : FiniteAdelicGeneralLinear E n ⧸ J) = c then 1 else 0,
    contDiff_infty.2 fun N => EisensteinContinuation.D.par_smooth ν cp N ℂ _ (contDiff_infty.1 sm N),
    (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(x⁻¹ * ·) ⁻¹' (J : Set (FiniteAdelicGeneralLinear E n)),
      Jo.preimage (by fun_prop), by simp [J.one_mem], fun x' hx' => by
        have : (QuotientGroup.mk x : FiniteAdelicGeneralLinear E n ⧸ J) = QuotientGroup.mk x' := QuotientGroup.eq.2 hx'
        simp only [this]⟩, fun g => ?_⟩
  beta_reduce
  by_cases hg : ψ g = c
  · have e2 : (QuotientGroup.mk (pF g.1) : FiniteAdelicGeneralLinear E n ⧸ J) = c := hg
    rw [if_pos hg, if_pos e2, mul_one, hh, eH]
    refine integral_congr_ae (.of_forall fun k => ?_)
    have hj : y⁻¹ * pF g.1 ∈ J := QuotientGroup.eq.1 (hy.trans e2.symm)
    have e3 : (pF (k.1⁻¹ * g).1 : FiniteAdelicGeneralLinear E n) = (pF k.1.1)⁻¹ * y * (y⁻¹ * pF g.1) := by
      rw [show (k.1⁻¹ * g).1 = (k.1.1)⁻¹ * g.1 from rfl, map_mul, map_inv]; group
    dsimp only [B0, χ]
    rw [e3, ind_mul _ hj, show (k.1⁻¹ * g).1 = (k.1⁻¹).1 * g.1 from rfl, archimedeanMatrix_mul]
    push_cast
    ring
  · have e2 : ¬ (QuotientGroup.mk (pF g.1) : FiniteAdelicGeneralLinear E n ⧸ J) = c := hg
    rw [if_neg hg, if_neg e2, mul_zero]
theorem exists_test (μ : Measure (AdelicUnitaryNN E n)) [μ.IsHaarMeasure] {U : Set (AdelicUnitaryNN E n)} (hU : U ∈ 𝓝 1) :
    ∃ (f : ArchimedeanMatrixH E n → ℝ) (J : Subgroup (FiniteAdelicGeneralLinear E n)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ IsOpen (J : Set (FiniteAdelicGeneralLinear E n)) ∧
      Continuous (B0 f J) ∧ HasCompactSupport (B0 f J) ∧ (∀ y, 0 ≤ B0 f J y) ∧ (∀ y, B0 f J y ≠ 0 → y ∈ U) ∧
      ∫ y, B0 f J y ∂μ = 1 := by
  let := linearOrderIndexH n
  obtain ⟨W, hW, W1⟩ := exists_compact_mem_nhds (1 : AdelicUnitaryNN E n)
  have ind : ∀ V ∈ 𝓝 (1 : AdelicUnitaryNN E n), ∃ V' ∈ 𝓝 (1 : GL (EvenUnitaryIndex n) (AdeleRingProduct E)), Subtype.val ⁻¹' V' ⊆ V := fun V hV => by
    rw [IsInducing.subtypeVal.nhds_eq_comap] at hV; exact mem_comap.1 hV
  obtain ⟨V, hV, hVU⟩ := ind _ (inter_mem hU W1)
  obtain ⟨U', hU', hUV⟩ := mem_comap.1 (LocalHarmonicAnalysis.FlathNumberField.nhds_L hV)
  obtain ⟨U1, h1, U2, h2, e1⟩ := mem_nhds_prod_iff.1 hU'
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := E) (ι := Fin 1)
  obtain ⟨J, Jo, hJ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_J (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) h2
  obtain ⟨f, f1, -, f3, f4, f5⟩ := exists_contDiff_tsupport_subset (n := ⊤) h1
  have pc : Continuous fun g : AdelicUnitaryNN E n => (pF g.1 : FiniteAdelicGeneralLinear E n) :=
    (glMap_cont (f := RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) continuous_snd).comp continuous_subtype_val
  have mc : Continuous fun g : AdelicUnitaryNN E n => (matL g.1 : ArchimedeanMatrixH E n) :=
    (continuous_pi fun i => continuous_pi fun j => (gl_entry_cont i j).fst).comp continuous_subtype_val
  have cI : Continuous fun g : AdelicUnitaryNN E n => (J : Set (FiniteAdelicGeneralLinear E n)).indicator (1 : FiniteAdelicGeneralLinear E n → ℝ) (pF g.1) :=
    (IsClopen.continuous_indicator ⟨J.isClosed_of_isOpen Jo, Jo⟩ continuous_const).comp pc
  have ac : ∀ f' : ArchimedeanMatrixH E n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f' → Continuous (B0 f' J) := fun f' hf =>
    (hf.continuous.comp mc).mul cI
  have sub : ∀ x, B0 f J x ≠ 0 → x ∈ U ∩ W := fun x hx =>
    hVU (hUV (e1 ⟨f1 (subset_tsupport _ (left_ne_zero_of_mul hx)),
      hJ (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hx))⟩))
  have as : HasCompactSupport (B0 f J) := HasCompactSupport.intro hW fun x hx => not_not.1 fun h => hx (sub x h).2
  have b0 : ∀ g : AdelicUnitaryNN E n, 0 ≤ (J : Set (FiniteAdelicGeneralLinear E n)).indicator (1 : FiniteAdelicGeneralLinear E n → ℝ) (pF g.1) := fun g =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have a0 : ∀ x, 0 ≤ B0 f J x := fun x => mul_nonneg (f4 ⟨_, rfl⟩).1 (b0 x)
  have a1 : B0 f J 1 ≠ 0 := by
    have : pF (1 : AdelicUnitaryNN E n).1 ∈ J := by
      show pF (1 : GL (EvenUnitaryIndex n) (AdeleRingProduct E)) ∈ J
      rw [map_one]; exact J.one_mem
    rw [B0, Set.indicator_of_mem this]
    simp [f5]
  have I0 : 0 < ∫ y, B0 f J y ∂μ := (ac f f3).integral_pos_of_hasCompactSupport_nonneg_nonzero as a0 a1
  obtain ⟨I, eI⟩ : ∃ I, I = ∫ y, B0 f J y ∂μ := ⟨_, rfl⟩
  rw [← eI] at I0
  have e2 : ∀ y, B0 (fun M => I⁻¹ * f M) J y = I⁻¹ * B0 f J y := fun y => by simp only [B0, mul_assoc]
  have sf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun M => I⁻¹ * f M := contDiff_const.mul f3
  refine ⟨_, J, sf, Jo, ac _ sf, ?_, fun y => ?_, fun y hy => ?_, ?_⟩
  · rw [funext e2]; exact as.mul_left
  · rw [e2]; have := a0 y; positivity
  · rw [e2] at hy; exact (sub y (right_ne_zero_of_mul hy)).1
  · simp only [e2]
    rw [integral_const_mul, ← eI, inv_mul_cancel₀ I0.ne']
end UnitaryWhittaker.UnitaryHeckeSmoothing
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryHeckeSmoothing
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ matL pF jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem starInvolution_inv (g : GL (Fin n) (AdeleRingProduct E)) : stU g⁻¹ = (stU g)⁻¹ := by
  simp only [stU, starGL_inv, map_inv]
theorem starInvolution_involutive (g : GL (Fin n) (AdeleRingProduct E)) : stU (stU g) = g := Units.ext (by
  refine Matrix.ext fun i j => ?_
  have e1 : ∀ (a : GL (Fin n) (AdeleRingProduct E)) i j, (stU a).val i j = star ((a⁻¹).val j.rev i.rev) := fun a i j => rfl
  rw [e1, ← starInvolution_inv, e1, star_star, inv_inv]
  simp)
theorem leviInvolution_involutive₂ (a : LA E n) : stA (stA a) = a := by
  simp only [stA, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, starInvolution_involutive, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]
theorem continuous_starInvolution : Continuous (stU : GL (Fin n) (AdeleRingProduct E) → GL (Fin n) (AdeleRingProduct E)) := by
  refine cont_gl (fun i j => ?_) fun i j => ?_
  · show Continuous fun a : GL (Fin n) (AdeleRingProduct E) => star ((a⁻¹).val j.rev i.rev)
    exact continuous_star.comp (gl_inv_entry_cont _ _)
  · show Continuous fun a : GL (Fin n) (AdeleRingProduct E) => ((stU a)⁻¹).val i j
    simp only [← starInvolution_inv]
    show Continuous fun a : GL (Fin n) (AdeleRingProduct E) => star ((a⁻¹⁻¹).val j.rev i.rev)
    simp only [inv_inv]
    exact continuous_star.comp (gl_entry_cont _ _)
theorem continuous_adelicGL_to_levi : Continuous (LocalHarmonicAnalysis.FlathNumberField.tG : GL (Fin n) (AdeleRingProduct E) → LA E n) :=
  ((continuous_pi fun w => glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_realComponent w)).prodMk
    (continuous_pi fun w => glMap_cont (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent w))).prodMk
    (glMap_cont (f := RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) continuous_snd)
theorem continuous_leviInvolution : Continuous (stA : LA E n → LA E n) :=
  continuous_adelicGL_to_levi.comp (continuous_starInvolution.comp LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous)
def τd (du : Bool) (a : LA E n) : LA E n := if du then stA a else a
theorem τd_τd (du : Bool) (a : LA E n) : τd du (τd du a) = a := by
  cases du <;> simp [τd, leviInvolution_involutive₂]
theorem τd_cont (du : Bool) : Continuous (τd (E := E) (n := n) du) := by
  cases du
  · exact continuous_id
  · exact continuous_leviInvolution
theorem continuous_absDet₂ : Continuous (adL : LA E n → ℝ) := AutomorphicRepresentationsGL.abDet_cont
theorem absDet_pos₂ (a : LA E n) : 0 < adL a := AutomorphicRepresentationsGL.ideleNorm_pos₂ _
theorem absDet_one₂ : adL (1 : LA E n) = 1 := by simp [adL, AutomorphicRepresentationsGL.adelicDet_one, AutomorphicRepresentationsGL.ideleNorm_one₂]
end UnitaryWhittaker.UnitaryHeckeSmoothing
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryHeckeSmoothing
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ matL pF jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
theorem siegelHeight_adelicLevi_mul (hs : SiegelHeightProperties E n) (a : LA E n) (z : AdelicUnitaryNN E n) : hH (mA a * z) = adL a * hH z := by
  have := hs.2.2.2.1 a 1 (one_mem _) z
  rwa [mul_one] at this
theorem log_siegelHeight_adelicLevi_mul (hs : SiegelHeightProperties E n) (a : LA E n) (z : AdelicUnitaryNN E n) :
    Real.log (hH (mA a * z)) = Real.log (adL a) + Real.log (hH z) := by
  rw [siegelHeight_adelicLevi_mul hs, Real.log_mul (absDet_pos₂ a).ne' (hs.2.1 z).ne']
theorem L_cont (hs : SiegelHeightProperties E n) : Continuous fun z : AdelicUnitaryNN E n => Real.log (hH z) := hs.1.log fun z => (hs.2.1 z).ne'
set_option synthInstance.maxHeartbeats 200000 in
theorem W_sec (hs : SiegelHeightProperties E n) (S : Setup π) {du : Bool} {w : AdelicUnitaryNN E n → ℂ} (hw : Sec π du w) {Bw : ℝ}
    (hb : ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2)) (μ : Measure (AdelicUnitaryNN E n)) [μ.IsHaarMeasure] {h : AdelicUnitaryNN E n → ℂ}
    (hc : Continuous h) (hsupp : HasCompactSupport h) (s : ℂ) (x : AdelicUnitaryNN E n) :
    ∃ φ ∈ π.1, ∀ a, Complex.exp (-s * (Real.log (hH (mA a * x)) : ℂ)) * LocalHarmonicAnalysis.CuspFormDecay.cv μ h
      (fun z => Complex.exp (s * (Real.log (hH z) : ℂ)) * w z) (mA a * x) =
      (adL a ^ ((n : ℝ) / 2) : ℝ) * φ (if du then stA a else a) := by
  set ρ : ℝ := (n : ℝ) / 2
  have Apos : ∀ b : LA E n, 0 < adL b ^ ρ := fun b => Real.rpow_pos_of_pos (absDet_pos₂ b) _
  have Ane : ∀ b : LA E n, ((adL b ^ ρ : ℝ) : ℂ) ≠ 0 := fun b => by exact_mod_cast (Apos b).ne'
  obtain ⟨P, hPd⟩ : ∃ P : AdelicUnitaryNN E n → LA E n → ℂ, ∀ y b,
      P y b = ((adL (τd du b) ^ ρ : ℝ) : ℂ)⁻¹ * w (mA (τd du b) * (x * y)) := ⟨_, fun _ _ => rfl⟩
  have hP : ∀ y, P y ∈ π.1 := fun y => by
    obtain ⟨φ, hφ, e⟩ := hw.2.2.2 (x * y)
    convert hφ using 1
    funext b
    have := e (τd du b)
    have e' : (if du then stA (τd du b) else τd du b) = b := τd_τd du b
    rw [e'] at this
    rw [hPd, this, ← mul_assoc, inv_mul_cancel₀ (Ane _), one_mul]
  obtain ⟨κ, hκd⟩ : ∃ κ : AdelicUnitaryNN E n → ℂ, ∀ y, κ y = Complex.exp (-s * (Real.log (hH x) : ℂ)) * h y *
    Complex.exp (s * (Real.log (hH (x * y)) : ℂ)) := ⟨_, fun _ => rfl⟩
  have cL := L_cont hs
  have cκ : Continuous κ := by
    have : Continuous fun y : AdelicUnitaryNN E n => Real.log (hH (x * y)) := cL.comp (continuous_const.mul continuous_id)
    rw [funext hκd]
    exact (continuous_const.mul hc).mul (continuous_const.mul (Complex.continuous_ofReal.comp this)).cexp
  have sκ : ∀ y, y ∉ tsupport h → κ y = 0 := fun y hy => by simp [hκd, image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨Q, hQd⟩ : ∃ Q : LA E n → ℂ, ∀ b, Q b = ∫ y, κ y * P y b ∂μ := ⟨_, fun _ => rfl⟩
  have claim1 : ∀ a, Complex.exp (-s * (Real.log (hH (mA a * x)) : ℂ)) * LocalHarmonicAnalysis.CuspFormDecay.cv μ h
      (fun z => Complex.exp (s * (Real.log (hH z) : ℂ)) * w z) (mA a * x) = (adL a ^ ρ : ℝ) * Q (τd du a) := by
    intro a
    simp only [LocalHarmonicAnalysis.CuspFormDecay.cv, hQd]
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [hPd, hκd, τd_τd]
    rw [mul_assoc (mA a) x y, log_siegelHeight_adelicLevi_mul hs a (x * y), log_siegelHeight_adelicLevi_mul hs a x]
    have hE : Complex.exp (-s * ((Real.log (adL a) + Real.log (hH x) : ℝ) : ℂ)) *
        Complex.exp (s * ((Real.log (adL a) + Real.log (hH (x * y)) : ℝ) : ℂ)) =
        Complex.exp (-s * (Real.log (hH x) : ℂ)) * Complex.exp (s * (Real.log (hH (x * y)) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc _ = (Complex.exp (-s * ((Real.log (adL a) + Real.log (hH x) : ℝ) : ℂ)) *
        Complex.exp (s * ((Real.log (adL a) + Real.log (hH (x * y)) : ℝ) : ℂ))) * h y * w (mA a * (x * y)) := by ring
      _ = (Complex.exp (-s * (Real.log (hH x) : ℂ)) * Complex.exp (s * (Real.log (hH (x * y)) : ℂ))) * h y *
          w (mA a * (x * y)) := by rw [hE]
      _ = _ := by
        rw [show ((adL a ^ ρ : ℝ) : ℂ) * (Complex.exp (-s * (Real.log (hH x) : ℂ)) * h y *
            Complex.exp (s * (Real.log (hH (x * y)) : ℂ)) * (((adL a ^ ρ : ℝ) : ℂ)⁻¹ * w (mA a * (x * y)))) =
          (Complex.exp (-s * (Real.log (hH x) : ℂ)) * Complex.exp (s * (Real.log (hH (x * y)) : ℂ))) * h y *
            w (mA a * (x * y)) * (((adL a ^ ρ : ℝ) : ℂ) * ((adL a ^ ρ : ℝ) : ℂ)⁻¹) by ring,
          mul_inv_cancel₀ (Ane a), mul_one]
  have cP : Continuous fun p : AdelicUnitaryNN E n × LA E n => P p.1 p.2 := by
    have c1 : Continuous fun p : AdelicUnitaryNN E n × LA E n => adL (τd du p.2) := continuous_absDet₂.comp ((τd_cont du).comp continuous_snd)
    simp only [hPd]
    refine ((Complex.continuous_ofReal.comp (c1.rpow_const fun p => .inl (absDet_pos₂ _).ne')).inv₀ fun p => Ane _).mul ?_
    exact hw.1.comp ((continuous_adelicSiegelLevi₂.comp ((τd_cont du).comp continuous_snd)).mul (continuous_const.mul continuous_fst))
  have hG : Continuous fun p : AdelicUnitaryNN E n × AutomorphicRepresentationsGL.G1 E (Fin n) => κ p.1 * P p.1 p.2.1 := by
    have c2 : Continuous fun p : AdelicUnitaryNN E n × AutomorphicRepresentationsGL.G1 E (Fin n) => ((p.1, p.2.1) : AdelicUnitaryNN E n × LA E n) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    exact (cκ.comp continuous_fst).mul (cP.comp c2)
  have bP : ∀ y b, ‖P y b‖ ≤ Bw * hH (x * y) ^ ρ := fun y b => by
    have := hb (mA (τd du b) * (x * y))
    rw [siegelHeight_adelicLevi_mul hs, Real.mul_rpow (absDet_pos₂ _).le (hs.2.1 _).le] at this
    simp only [hPd, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Apos _).le]
    rw [inv_mul_le_iff₀ (Apos _)]
    linarith [this]
  have cb : Continuous fun y => ‖κ y‖ * (Bw * hH (x * y) ^ ρ) :=
    cκ.norm.mul (continuous_const.mul ((hs.1.comp (continuous_const.mul continuous_id)).rpow_const
      fun _ => .inl (hs.2.1 _).ne'))
  have sb : HasCompactSupport fun y => ‖κ y‖ * (Bw * hH (x * y) ^ ρ) :=
    HasCompactSupport.intro hsupp fun y hy => by simp [sκ y hy]
  have hD := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField E n S.μL S.DL S.haarL S.fdL).1
  have hmem := EisensteinContinuation.C.int_mem hD S.cusp.1 (ν := μ) (G := fun y (a : AutomorphicRepresentationsGL.G1 E (Fin n)) => κ y * P y a.1) hG.measurable
    (fun y => Submodule.mem_map.2 ⟨κ y • P y, π.1.smul_mem _ (hP y), rfl⟩)
    (cb.integrable_of_hasCompactSupport sb) cb.measurable fun y a => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bP y a.1) (norm_nonneg _)
  obtain ⟨Q', hQ', eQ⟩ := Submodule.mem_map.1 hmem
  have hQp : ∀ b, Q b = Q (AutomorphicRepresentationsGL.pj b).1 := fun b => by
    rw [hQd, hQd]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have := AutomorphicRepresentationsGL.Cen.eq S.cen (hP y) b
    simp only [zero_mul, Complex.exp_zero, one_mul] at this
    dsimp only
    rw [this]
  have eQQ : Q' = Q := funext fun b => by
    have := AutomorphicRepresentationsGL.Cen.eq S.cen hQ' b
    simp only [zero_mul, Complex.exp_zero, one_mul] at this
    rw [this, hQp b, hQd]
    exact congrFun eQ (AutomorphicRepresentationsGL.pj b)
  exact ⟨Q, eQQ ▸ hQ', claim1⟩
end UnitaryWhittaker.UnitaryHeckeSmoothing
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnitaryHeckeSmoothing
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK AdelicMaximalCompact₂ matL pF jG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
def heightPowerMul (s : ℂ) (w : AdelicUnitaryNN E n → ℂ) (z : AdelicUnitaryNN E n) : ℂ := Complex.exp (s * (Real.log (hH z) : ℂ)) * w z
theorem continuous_heightPowerMul (hs : SiegelHeightProperties E n) (s : ℂ) {w : AdelicUnitaryNN E n → ℂ} (hw : Continuous w) : Continuous (heightPowerMul s w) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp (L_cont hs))).cexp.mul hw
theorem heightPowerMul_add (s : ℂ) (a b : AdelicUnitaryNN E n → ℂ) : heightPowerMul s (a + b) = heightPowerMul s a + heightPowerMul s b := funext fun z => by
  simp [heightPowerMul, mul_add]
theorem heightPowerMul_smul (s c : ℂ) (a : AdelicUnitaryNN E n → ℂ) : heightPowerMul s (c • a) = c • heightPowerMul s a := funext fun z => by
  simp [heightPowerMul, mul_left_comm]
theorem L_k (hs : SiegelHeightProperties E n) (z : AdelicUnitaryNN E n) {k} (hk : k ∈ AdelicMaximalCompactH E n) : Real.log (hH (z * k)) = Real.log (hH z) := by
  rw [hs.2.2.2.2.1 z k hk]
theorem L_u (hs : SiegelHeightProperties E n) (z : AdelicUnitaryNN E n) {u} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : Real.log (hH (u * z)) = Real.log (hH z) := by
  have := hs.2.2.2.1 1 u hu z
  rw [map_one, one_mul, absDet_one₂, one_mul] at this
  rw [this]
theorem efix_heightPowerMul (hs : SiegelHeightProperties E n) (s : ℂ) {f w : AdelicUnitaryNN E n → ℂ} (hw : HasCompactTypeInTranslateSpan f w) : HasCompactTypeInTranslateSpan f (heightPowerMul s w) := fun x => by
  have : UnitaryWhittaker.onK (heightPowerMul s w) x = Complex.exp (s * (Real.log (hH x) : ℂ)) • UnitaryWhittaker.onK w x := funext fun k => by
    simp only [UnitaryWhittaker.onK, heightPowerMul, Pi.smul_apply, smul_eq_mul, L_k hs x k.2]
  rw [this]; exact Submodule.smul_mem _ _ (hw x)
variable {f : AdelicUnitaryNN E n → ℂ} {μ : Measure (AdelicUnitaryNN E n)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem W_gen (hs : SiegelHeightProperties E n) (S : Setup π) {du0 : Bool} (hf : Sec π du0 f) {du : Bool} {w : AdelicUnitaryNN E n → ℂ}
    (hw : Sec π du w) (hE : HasCompactTypeInTranslateSpan f w) {Bw : ℝ} (hb : ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2)) {h : AdelicUnitaryNN E n → ℂ}
    (hh : IsTest f h) (s : ℂ) : heightPowerMul (-s) (LocalHarmonicAnalysis.CuspFormDecay.cv μ h (heightPowerMul s w)) ∈ 𝒲 π f du := by
  obtain ⟨hc, hsupp⟩ := test_mem hh.1
  have cF := continuous_heightPowerMul hs (-s) (continuous_convolution₂ (μ := μ) hc hsupp (continuous_heightPowerMul hs s hw.1))
  have hEF : HasCompactTypeInTranslateSpan f (heightPowerMul (-s) (LocalHarmonicAnalysis.CuspFormDecay.cv μ h (heightPowerMul s w))) :=
    efix_heightPowerMul hs (-s) (hasCompactTypeOf_convolution (K := AdelicMaximalCompactH E n) hf.2.1 hc hsupp hh.2 (continuous_heightPowerMul hs s hw.1))
  refine Submodule.subset_span ⟨⟨cF, levelThetaFixedPoints_fd hf.2.1 hEF, fun u hu x => ?_, fun x => W_sec hs S hw hb μ hc hsupp s x⟩,
    hEF⟩
  simp only [heightPowerMul, LocalHarmonicAnalysis.CuspFormDecay.cv, L_u hs x hu]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [mul_assoc u x y, L_u hs _ hu, hw.2.2.1 u hu]
theorem W_span (hs : SiegelHeightProperties E n) (S : Setup π) {du0 : Bool} (hf : Sec π du0 f) {du : Bool}
    (hbd : ∀ w, Sec π du w → HasCompactTypeInTranslateSpan f w → ∃ Bw, ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2)) {h : AdelicUnitaryNN E n → ℂ}
    (hh : IsTest f h) (s : ℂ) : ∀ w ∈ 𝒲 π f du, Continuous w ∧ HasCompactTypeInTranslateSpan f w ∧
      heightPowerMul (-s) (LocalHarmonicAnalysis.CuspFormDecay.cv μ h (heightPowerMul s w)) ∈ 𝒲 π f du := by
  obtain ⟨hc, hsupp⟩ := test_mem hh.1
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw' =>
    obtain ⟨Bw, hB⟩ := hbd w hw'.1 hw'.2
    exact ⟨hw'.1.1, hw'.2, W_gen (μ := μ) hs S hf hw'.1 hw'.2 hB hh s⟩
  | zero =>
    refine ⟨continuous_zero, fun x => zero_mem _, ?_⟩
    convert zero_mem (𝒲 π f du)
    funext z
    simp [heightPowerMul, LocalHarmonicAnalysis.CuspFormDecay.cv]
  | add a b _ _ ha hb =>
    refine ⟨ha.1.add hb.1, fun x => add_mem (ha.2.1 x) (hb.2.1 x), ?_⟩
    rw [heightPowerMul_add, convolution_add_right₂ hc hsupp (continuous_heightPowerMul hs s ha.1) (continuous_heightPowerMul hs s hb.1), heightPowerMul_add]
    exact add_mem ha.2.2 hb.2.2
  | smul c a _ ha =>
    refine ⟨ha.1.const_smul c, fun x => Submodule.smul_mem _ c (ha.2.1 x), ?_⟩
    rw [heightPowerMul_smul, convolution_smul_right₂, heightPowerMul_smul]
    exact Submodule.smul_mem _ c ha.2.2
end UnitaryWhittaker.UnitaryHeckeSmoothing
end
end
