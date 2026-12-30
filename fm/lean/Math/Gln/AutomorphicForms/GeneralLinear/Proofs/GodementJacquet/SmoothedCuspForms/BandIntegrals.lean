import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.RealScalarMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.CuspidalPairingNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.CentralAverage (logNormDet_unipotent_mul₂ logNormDet_rat_mul logNorm_one₂)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem tinv_dia_eq_inv (z : (Ad k)ˣ) : transposeInverse₃ (blockScalarDiagonal m z : G k m) = (blockScalarDiagonal m z)⁻¹ := by
  apply Units.ext
  show ((blockScalarDiagonal m z : G k m).inv)ᵀ = (blockScalarDiagonal m z : G k m).inv
  simp [blockScalarDiagonal]

theorem lnd_tinv_eq_neg (hb : St_base) (hw : InverseTransposeLongWeylRules) (g : G k m) : lnd (transposeInverse₃ g) = -lnd g := by
  have hl := hb.ln k
  unfold lnd
  rw [((hw (Ad k) m).1 g g).2.2]
  have := hl.mul (GeneralLinearGroup.det g) (GeneralLinearGroup.det g)⁻¹
  rw [mul_inv_cancel, logNorm_one₂ hl] at this
  linarith

theorem exists_hasModerateGrowthOfOrder_mul_exp_lnd (hb : St_base) (ht : St_ht) (ht2 : St_ht2) {φ : G k m → ℂ} (hc : Continuous φ)
    (hbd : ∃ C, ∀ g, ‖φ g‖ ≤ C) (y : ℂ) : ∃ r, HasModerateGrowthOfOrder r fun x => φ x * exp (y * lnd x) := by
  obtain ⟨C, hC⟩ := hbd
  obtain ⟨c, hc1, -⟩ := ht2 k m
  obtain ⟨N, hN⟩ := exists_nat_ge (|y.re| * c)
  have ho := hb.om k m
  refine ⟨N, hc.mul (continuous_exp.comp (continuous_const.mul (continuous_ofReal.comp ho.lnd.1))),
    C * Real.exp N, fun g => ?_⟩
  have h1 : 1 ≤ hh g := ((ht k m).one g).1
  have hlog : 0 ≤ Real.log (hh g) := Real.log_nonneg h1
  rw [norm_mul, Complex.norm_exp]
  have hre : (y * (lnd g : ℂ)).re = y.re * lnd g := by simp
  rw [hre]
  have h2 : y.re * lnd g ≤ N * (1 + Real.log (hh g)) := by
    calc y.re * lnd g ≤ |y.re * lnd g| := le_abs_self _
      _ = |y.re| * |lnd g| := abs_mul _ _
      _ ≤ |y.re| * (c * (1 + Real.log (hh g))) := mul_le_mul_of_nonneg_left (hc1 g) (abs_nonneg _)
      _ = (|y.re| * c) * (1 + Real.log (hh g)) := by ring
      _ ≤ N * (1 + Real.log (hh g)) := mul_le_mul_of_nonneg_right hN (by linarith)
  have h3 : Real.exp (N * (1 + Real.log (hh g))) = Real.exp N * hh g ^ N := by
    rw [mul_add, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
  calc ‖φ g‖ * Real.exp (y.re * lnd g) ≤ C * Real.exp (N * (1 + Real.log (hh g))) :=
        mul_le_mul (hC g) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le ((norm_nonneg _).trans (hC g))
    _ = C * Real.exp N * hh g ^ N := by rw [h3]; ring

theorem exists_bound_on_band_of_isRapidlyDecreasingOnBands {E : G k m → ℂ} (h : IsRapidlyDecreasingOnBands E) (a b : ℝ) : ∃ C, ∀ g, lnd g ∈ Set.Icc a b → ‖E g‖ ≤ C := by
  obtain ⟨C, hC⟩ := h 0 a b
  refine ⟨C, fun g hg => ?_⟩
  obtain ⟨γ, h1⟩ := hC g hg
  simpa using h1

variable [AdeleTopologyProperties k]

theorem hasModerateGrowthOfOrder_comp_tinv (hb : St_base) (ht : St_ht) {r : ℕ} {D : G k m → ℂ} (h : HasModerateGrowthOfOrder r D) : HasModerateGrowthOfOrder r (D ∘ transposeInverse₃) := by
  obtain ⟨hc, C, hC⟩ := h
  have hC0 : 0 ≤ C := by
    have h0 := hC 1
    have h1 := ((ht k m).one (1 : G k m)).1
    by_contra hneg
    have : C * hh (1 : G k m) ^ r < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) (pow_pos (by linarith) r)
    linarith [norm_nonneg (D 1)]
  refine ⟨hc.comp (hb.unimodular₂ k m).2.1, C * (m + 1) ^ r, fun g => ?_⟩
  have h1 := ((ht k m).one (transposeInverse₃ g)).1
  calc ‖D (transposeInverse₃ g)‖ ≤ C * hh (transposeInverse₃ g) ^ r := hC _
    _ ≤ C * ((m + 1) * hh g) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ((ht k m).one g).2.2.1 r) hC0
    _ = C * (m + 1) ^ r * hh g ^ r := by rw [mul_pow]; ring

theorem integral_quotient_mul_right₂ (hb : St_base) (Ψ : G k m → ℂ) (hΨ : Measurable Ψ) (hQ : IsInvariantRationalUnipotentFromRow m Ψ) (y : G k m) :
    ∫ g, Ψ (g * y) ∂qm k m m = ∫ g, Ψ g ∂qm k m m := by
  have := (hb.trans (G k m) (G k m) (qm k m m) (qm k m m) (fun g => Ψ (g * y)) Ψ 1 one_pos
    (hΨ.comp (continuous_mul_const y).measurable) hΨ (fun h hh _ => by
      rw [ENNReal.ofReal_one, one_mul]
      exact (hb.right k m m (h ∘ Ψ) (hh.comp hΨ) (fun γ g hγ => by
        simp only [Function.comp, hQ γ g hγ])).1 y)).2
  rw [this, Complex.ofReal_one, one_mul]

theorem shift (hb : St_base) (F : G k m → ℂ) (hF : Measurable F) (hQ : IsInvariantRationalUnipotentFromRow m F) (z : (Ad k)ˣ) (w : ℝ) (cF : ℂ)
    (hz : lnd (blockScalarDiagonal m z : G k m) = -w) (hc : ∀ g, F (blockScalarDiagonal m z * g) = cF * F g) (a b : ℝ) :
    ∫ g in {g | lnd g ∈ Set.Ico a b}, F g ∂qm k m m =
      cF * ∫ g in {g | lnd g ∈ Set.Ico (a + w) (b + w)}, F g ∂qm k m m := by
  have ho := hb.om k m
  set S := {g : G k m | lnd g ∈ Set.Ico a b} with hSd
  set S' := {g : G k m | lnd g ∈ Set.Ico (a + w) (b + w)} with hSd'
  have hS : MeasurableSet S := ho.lnd.1.measurable measurableSet_Ico
  have hS' : MeasurableSet S' := ho.lnd.1.measurable measurableSet_Ico
  have hmem : ∀ g, blockScalarDiagonal m z * g ∈ S ↔ g ∈ S' := by
    intro g
    show lnd (blockScalarDiagonal m z * g) ∈ Set.Ico a b ↔ lnd g ∈ Set.Ico (a + w) (b + w)
    rw [ho.lnd.2.1, hz, Set.mem_Ico, Set.mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hSγ : ∀ γ g, rat γ * g ∈ S ↔ g ∈ S := by
    intro γ g
    show lnd (rat γ * g) ∈ Set.Ico a b ↔ lnd g ∈ Set.Ico a b
    rw [logNormDet_rat_mul ho]
  have hQ0 : IsInvariantRationalUnipotentFromRow m (S.indicator F) := by
    intro γ g hγ
    by_cases hg : g ∈ S
    · rw [Set.indicator_of_mem ((hSγ γ g).2 hg), Set.indicator_of_mem hg, hQ γ g hγ]
    · rw [Set.indicator_of_notMem (fun h => hg ((hSγ γ g).1 h)), Set.indicator_of_notMem hg]
  rw [← integral_indicator hS, ← integral_indicator hS', ← integral_quotient_mul_right₂ hb (S.indicator F) (hF.indicator hS) hQ0 (blockScalarDiagonal m z),
    ← integral_const_mul]
  congr 1; funext g
  rw [← GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃]
  by_cases hg : g ∈ S'
  · rw [Set.indicator_of_mem ((hmem g).2 hg), Set.indicator_of_mem hg, hc]
  · rw [Set.indicator_of_notMem (fun h => hg ((hmem g).1 h)), Set.indicator_of_notMem hg, mul_zero]

theorem cu_mul_exp_lnd (hb : St_base) {φ : G k m → ℂ} (h : IsCuspidalFunction₂ φ) (y : ℂ) : IsCuspidalFunction₂ fun x => φ x * exp (y * lnd x) := by
  have ho := hb.om k m
  have hl := hb.ln k
  refine ⟨fun γ g hγ => by simp only [logNormDet_rat_mul ho, h.1 γ g hγ], fun i hi hi' g => ?_⟩
  simp only [logNormDet_unipotent_mul₂ hl ho]
  have := h.2 i hi hi' g
  unfold avg at this ⊢
  rw [integral_mul_const, this, zero_mul]

theorem cv_mul_left_eq_mul_cv (α : G k m → ℝ) (F : G k m → ℂ) (u : G k m) (c : ℂ) (h : ∀ g, F (u * g) = c * F g) (g : G k m) :
    cv α F (u * g) = c * cv α F g := by
  unfold cv
  rw [← integral_const_mul]
  congr 1; funext y; rw [mul_assoc, h]; ring

theorem integrableOn_band_of_bounded (hb : St_base) (hband : BandVolumeFinite) (hm : 0 < m) {E : G k m → ℂ} (hc : Continuous E) (a b : ℝ)
    (hB : ∃ C, ∀ g, lnd g ∈ Set.Icc a b → ‖E g‖ ≤ C) : IntegrableOn E {g | lnd g ∈ Set.Icc a b} (qm k m m) := by
  obtain ⟨C, hC⟩ := hB
  have ho := hb.om k m
  refine Measure.integrableOn_of_bounded (M := C) ((hband k m hm).1 a b).ne hc.aestronglyMeasurable ?_
  exact ae_restrict_of_forall_mem (ho.lnd.1.measurable measurableSet_Icc) hC

end GeneralLinearForms.GodementJacquet.CuspidalPairingNonvanishing
