import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.LevelDrop.UnitBallIndicator

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelDrop
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)
open GeneralLinearForms.Proofs₂.FourierFinitePlace (pr norm_matrixPairing_le RightMulMatrix₂ matrixPairing_add pr_add_right₃ triv int_right)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ} {t : v.adicCompletion k}

def ir (t : v.adicCompletion k) (w x : Mx (m + 1) (v.adicCompletion k)) : ℂ := if ‖LastRowAsColumn x - LastRowAsColumn w‖ ≤ ‖t‖ then 1 else 0

theorem ir_add_eq_of_norm_le (Bs : AdeleComponentProperties k) (w x z : Mx (m + 1) (v.adicCompletion k)) (hz : ‖z‖ ≤ ‖t‖) : ir t w (x + z) = ir t w x := by
  unfold ir
  have : LastRowAsColumn (x + z) - LastRowAsColumn w = (LastRowAsColumn x - LastRowAsColumn w) + LastRowAsColumn z := by rw [lastRowAsColumn_add]; abel
  simp only [this, norm_add_le_iff_of_norm_le Bs (norm_nonneg t) ((norm_RR_le_norm z).trans hz)]

theorem E1_of : of (E1 : Mx (m + 1) (v.adicCompletion k)) = ((1 : GL (Fin (m + 1)) (v.adicCompletion k))).val := by
  ext a b
  simp [E1, Matrix.one_apply]

theorem UL_of_periodic_of_support_norm_le (ht0 : t ≠ 0) (G : Mx (m + 1) (v.adicCompletion k) → ℂ) (hper : ∀ x z, ‖z‖ ≤ ‖t‖ → G (x + z) = G x) (hsup : ∀ x, G x ≠ 0 → ‖x‖ ≤ 1) : IsUniformlyLocallyConstantBounded G := by
  refine ⟨⟨‖t‖, norm_pos_iff.2 ht0, fun x x' hd => ?_⟩, 1, zero_le_one, hsup⟩
  have := hper x (x' - x) (by rw [← dist_eq_norm, dist_comm]; exact hd.le)
  rw [← this]; congr 1; abel

theorem W_ne (Bs : AdeleComponentProperties k) [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (ht0 : t ≠ 0) (ht1 : ‖t‖ < 1) :
    ∫ x, eK (fun _ => 1) x * ir t E1 x ∂muM μ (m + 1) (m + 1) ≠ 0 := by
  have := lf (m := m) μ
  have j0 : (Measure.pi fun _ : Fin (m + 1) => μ).IsOpenPosMeasure := inferInstance
  have j1 : SigmaFinite (Measure.pi fun _ : Fin (m + 1) => μ) := inferInstance
  have j2 : (muM μ (m + 1) (m + 1)).IsOpenPosMeasure :=
    (inferInstance : (Measure.pi fun _ : Fin (m + 1) => Measure.pi fun _ : Fin (m + 1) => μ).IsOpenPosMeasure)
  set c : Mx (m + 1) (v.adicCompletion k) → ℂ := fun x => eK (fun _ => 1) x * ir t E1 x with hc
  have hv : ∀ x, c x = 0 ∨ c x = 1 := by
    intro x
    simp only [hc, ir]
    by_cases h : ∃ y ∈ KO v (m + 1), of x = y.val
    · obtain ⟨y, hy, hx⟩ := h
      rw [extendFromIntegralGL_apply_of_mem _ hy hx]
      split_ifs <;> simp
    · push Not at h
      rw [extendFromIntegralGL_eq_zero _ h]; simp
  have hU : IsUniformlyLocallyConstantBounded c := UL_of_periodic_of_support_norm_le ht0 c (fun x z hz => by
      simp only [hc]
      rw [ir_add_eq_of_norm_le Bs _ _ _ hz, eK_add_eq_of_norm_le Bs ht1 _ (fun _ _ _ _ => rfl) hz]) (fun x hx => by
      obtain ⟨y, hy, e⟩ := exists_mem_of_extendFromIntegralGL_ne_zero Bs _ (left_ne_zero_of_mul hx)
      exact norm_le_one_of_eq_integralGL Bs hy e)
  obtain ⟨a, b⟩ := isLocallyConstant_and_hasCompactSupport_of_ul hU
  have hre : ∀ x, c x = (((c x).re : ℝ) : ℂ) := fun x => by rcases hv x with h | h <;> simp [h]
  have hpos : 0 < ∫ x, (c x).re ∂muM μ (m + 1) (m + 1) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := E1) (Complex.continuous_re.comp a.continuous)
      (b.comp_left (g := Complex.re) Complex.zero_re) (fun x => by rcases hv x with h | h <;> simp [h]) ?_
    have : c E1 = 1 := by
      simp only [hc, ir]
      rw [extendFromIntegralGL_apply_of_mem _ (one_mem _) E1_of]
      simp
    simp [this]
  have e : ∫ x, c x ∂muM μ (m + 1) (m + 1) = ((∫ x, (c x).re ∂muM μ (m + 1) (m + 1) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall hre)
  rw [e]
  exact_mod_cast hpos.ne'

theorem TB_sub_eq_sub (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (v.adicCompletion k)) (x y : Mx (m + 1) (v.adicCompletion k)) : RightMulMatrix₂ A (x - y) = RightMulMatrix₂ A x - RightMulMatrix₂ A y := by
  funext a b
  have : of (x - y) = of x - of y := rfl
  show (of (x - y) * A) a b = (of x * A) a b - (of y * A) a b
  rw [this, Matrix.sub_mul]
  rfl

theorem ir_TB_TB_of_mem_KO (Bs : AdeleComponentProperties k) {κ : GL (Fin (m + 1)) (v.adicCompletion k)} (hκ : κ ∈ KO v (m + 1)) (x : Mx (m + 1) (v.adicCompletion k)) :
    ir t (RightMulMatrix₂ κ.val E1) (RightMulMatrix₂ κ.val x) = ir t E1 x := by
  unfold ir
  simp only [← RR_sub_eq_sub, ← TB_sub_eq_sub, row_mul Bs hκ _ (norm_nonneg t)]

theorem eK_mul_ir_zero_eq_zero (Bs : AdeleComponentProperties k) (ht1 : ‖t‖ < 1) (f : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (x : Mx (m + 1) (v.adicCompletion k)) : eK f x * ir t 0 x = 0 := by
  by_cases h : ∃ y ∈ KO v (m + 1), of x = y.val
  · obtain ⟨y, hy, hx⟩ := h
    have : ¬ ‖LastRowAsColumn x - LastRowAsColumn 0‖ ≤ ‖t‖ := by
      intro hh
      rw [← RR_sub_eq_sub, sub_zero, norm_RR_le_iff _ (norm_nonneg _)] at hh
      have h2 := mul_le Bs (of x) y.inv (Fin.last m) (Fin.last m) (norm_nonneg t) zero_le_one hh (fun i => (norm_entries_le_one_of_mem_integralGL₂ Bs hy i _).2)
      rw [hx, y.val_inv, Matrix.one_apply_eq, norm_one, mul_one] at h2
      linarith
    simp [ir, this]
  · push Not at h
    rw [extendFromIntegralGL_eq_zero _ h, zero_mul]

end GeneralLinearForms.Proofs₂.LocalLevelDrop
