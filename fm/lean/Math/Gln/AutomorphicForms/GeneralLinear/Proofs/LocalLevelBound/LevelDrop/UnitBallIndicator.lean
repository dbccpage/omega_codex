import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.LevelDrop.RowBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelDrop
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound
open GeneralLinearForms.Proofs₂.LocalFourierIndicator (orth nle um norm_add_le_iff_of_norm_le)
open GeneralLinearForms.Proofs₂.FourierFinitePlace (pr norm_matrixPairing_le RightMulMatrix₂ matrixPairing_add pr_add_right₃ triv integral_character_closedBall vol_pos character_trivial_on_ball_iff)
open GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds (IsUniformlyLocallyConstantBounded isLocallyConstant_and_hasCompactSupport_of_ul)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

theorem lastRowAsColumn_add (x y : Mx (m + 1) (v.adicCompletion k)) : LastRowAsColumn (x + y) = LastRowAsColumn x + LastRowAsColumn y := by
  funext a b
  by_cases h : b = Fin.last m <;> simp [LastRowAsColumn, h]

def ib (Ξ : Mx (m + 1) (v.adicCompletion k)) : ℂ := if ‖Ξ‖ ≤ 1 then 1 else 0

variable {η : v.adicCompletion k → ℂ} {t : v.adicCompletion k}

theorem eta_per (Bs : AdeleComponentProperties k) (h : Chr η ‖t‖) {Ξ ζ Y Z : Mx (m + 1) (v.adicCompletion k)} (h1 : ‖Ξ‖ ≤ 1) (h2 : ‖Y + Z‖ ≤ 1) (h3 : ‖ζ‖ ≤ ‖t‖) (h4 : ‖Z‖ ≤ ‖t‖) :
    η (pr (Ξ + ζ) (Y + Z)) = η (pr Ξ Y) := by
  rw [matrixPairing_add, pr_add_right₃, h.add, h.add, triv Bs h (x := Ξ) (y := Z) h1 (by simpa using h4), triv Bs h (x := ζ) (y := Y + Z) h3 (by nlinarith [norm_nonneg t]), mul_one, mul_one]

section
variable [ProperSpace (v.adicCompletion k)] (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure]

theorem sf : SigmaFinite (muM μ (m + 1) (m + 1)) := by
  have j1 : SigmaFinite (Measure.pi fun _ : Fin (m + 1) => μ) := inferInstance
  exact (inferInstance : SigmaFinite (Measure.pi fun _ : Fin (m + 1) => Measure.pi fun _ : Fin (m + 1) => μ))

theorem lf : IsLocallyFiniteMeasure (muM μ (m + 1) (m + 1)) := by
  have j1 : SigmaFinite (Measure.pi fun _ : Fin (m + 1) => μ) := inferInstance
  have j2 : IsLocallyFiniteMeasure (Measure.pi fun _ : Fin (m + 1) => μ) := inferInstance
  exact (inferInstance : IsLocallyFiniteMeasure (Measure.pi fun _ : Fin (m + 1) => Measure.pi fun _ : Fin (m + 1) => μ))

theorem integral_unitBall_indicator_mul_character (Bs : AdeleComponentProperties k) (h : Chr η ‖t‖) (Y : Mx (m + 1) (v.adicCompletion k)) :
    ∫ Ξ, ib Ξ * η (pr Ξ Y) ∂muM μ (m + 1) (m + 1) = if ‖Y‖ ≤ ‖t‖ then (((muM μ (m + 1) (m + 1)).real (Metric.closedBall 0 1) : ℝ) : ℂ) else 0 := by
  have := integral_character_closedBall Bs μ h zero_le_one Y
  have c := character_trivial_on_ball_iff Bs h (one_ne_zero) Y
  rw [norm_one, div_one] at c
  simp only [c] at this
  exact this

theorem integrable_uncurry_ball_character (Bs : AdeleComponentProperties k) (h : Chr η ‖t‖) (ht0 : t ≠ 0) (ht1 : ‖t‖ < 1) (G : Mx (m + 1) (v.adicCompletion k) → ℂ) (hper : ∀ x z, ‖z‖ ≤ ‖t‖ → G (x + z) = G x)
    (hsup : ∀ x, G x ≠ 0 → ‖x‖ ≤ 1) (Y₀ : Mx (m + 1) (v.adicCompletion k)) (hY : ‖Y₀‖ ≤ 1) :
    Integrable (Function.uncurry fun x Ξ => G x * (ib Ξ * η (pr Ξ (LastRowAsColumn x - Y₀)))) ((muM μ (m + 1) (m + 1)).prod (muM μ (m + 1) (m + 1))) := by
  have hU : IsUniformlyLocallyConstantBounded (Function.uncurry fun (x Ξ : Mx (m + 1) (v.adicCompletion k)) => G x * (ib Ξ * η (pr Ξ (LastRowAsColumn x - Y₀)))) := by
    refine ⟨⟨‖t‖, norm_pos_iff.2 ht0, ?_⟩, 1, zero_le_one, ?_⟩
    · rintro ⟨x, Ξ⟩ ⟨x', Ξ'⟩ hd
      rw [dist_eq_norm, Prod.norm_def] at hd
      have d1 : ‖x' - x‖ ≤ ‖t‖ := by rw [norm_sub_rev]; exact ((le_max_left _ _).trans_lt hd).le
      have d2 : ‖Ξ' - Ξ‖ ≤ ‖t‖ := by rw [norm_sub_rev]; exact ((le_max_right _ _).trans_lt hd).le
      obtain ⟨z, rfl⟩ : ∃ z, x' = x + z := ⟨x' - x, by abel⟩
      obtain ⟨ζ, rfl⟩ : ∃ ζ, Ξ' = Ξ + ζ := ⟨Ξ' - Ξ, by abel⟩
      rw [add_sub_cancel_left] at d1 d2
      simp only [Function.uncurry]
      rw [hper x z d1]
      have e : ib (Ξ + ζ) = ib Ξ := by
        unfold ib
        simp only [norm_add_le_iff_of_norm_le Bs zero_le_one (d2.trans ht1.le)]
      rw [e]
      by_cases g0 : G x = 0
      · simp [g0]
      by_cases i0 : ‖Ξ‖ ≤ 1
      · have hx := hsup x g0
        have : LastRowAsColumn (x + z) - Y₀ = (LastRowAsColumn x - Y₀) + LastRowAsColumn z := by rw [lastRowAsColumn_add]; abel
        rw [this, eta_per Bs h i0 ?_ d2 ((norm_RR_le_norm z).trans d1)]
        rw [← this, sub_eq_add_neg]
        refine um Bs zero_le_one ((norm_RR_le_norm _).trans (um Bs zero_le_one hx (d1.trans ht1.le))) (by rwa [norm_neg])
      · simp [ib, i0]
    · rintro ⟨x, Ξ⟩ hne
      simp only [Function.uncurry] at hne
      rw [Prod.norm_def]
      refine max_le (hsup x (left_ne_zero_of_mul hne)) ?_
      by_contra i0
      exact hne (by simp [ib, i0])
  obtain ⟨a, b⟩ := isLocallyConstant_and_hasCompactSupport_of_ul hU
  have := sf (m := m) μ
  have := lf (m := m) μ
  exact a.continuous.integrable_of_hasCompactSupport b

theorem fubini_integral_swap_ball_character (Bs : AdeleComponentProperties k) (h : Chr η ‖t‖) (ht0 : t ≠ 0) (ht1 : ‖t‖ < 1) (G : Mx (m + 1) (v.adicCompletion k) → ℂ) (hper : ∀ x z, ‖z‖ ≤ ‖t‖ → G (x + z) = G x)
    (hsup : ∀ x, G x ≠ 0 → ‖x‖ ≤ 1) (Y₀ : Mx (m + 1) (v.adicCompletion k)) (hY : ‖Y₀‖ ≤ 1) :
    ∫ x, G x * ∫ Ξ, ib Ξ * η (pr Ξ (LastRowAsColumn x - Y₀)) ∂muM μ (m + 1) (m + 1) ∂muM μ (m + 1) (m + 1) =
      ∫ Ξ, (ib Ξ * η (pr Ξ (-Y₀))) * ∫ x, G x * η (pr Ξ (LastRowAsColumn x)) ∂muM μ (m + 1) (m + 1) ∂muM μ (m + 1) (m + 1) := by
  have := sf (m := m) μ
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integrable_uncurry_ball_character μ Bs h ht0 ht1 G hper hsup Y₀ hY)]
  refine integral_congr_ae (Eventually.of_forall fun Ξ => integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only []
  rw [sub_eq_add_neg, pr_add_right₃, h.add]
  ring

theorem avg (Bs : AdeleComponentProperties k) (h : Chr η ‖t‖) (ht0 : t ≠ 0) (ht1 : ‖t‖ < 1) (G : Mx (m + 1) (v.adicCompletion k) → ℂ) (hper : ∀ x z, ‖z‖ ≤ ‖t‖ → G (x + z) = G x)
    (hsup : ∀ x, G x ≠ 0 → ‖x‖ ≤ 1) (Y₀ Y₁ : Mx (m + 1) (v.adicCompletion k)) (hY₀ : ‖Y₀‖ ≤ 1) (hY₁ : ‖Y₁‖ ≤ 1)
    (hT : ∀ Ξ : Mx (m + 1) (v.adicCompletion k), ‖Ξ‖ ≤ 1 → (∃ a, ‖Ξ a (Fin.last m)‖ = 1) → ∫ x, G x * η (pr Ξ (LastRowAsColumn x)) ∂muM μ (m + 1) (m + 1) = 0)
    (hYY : ∀ Ξ : Mx (m + 1) (v.adicCompletion k), ‖Ξ‖ ≤ 1 → (∀ a, ‖Ξ a (Fin.last m)‖ < 1) → η (pr Ξ (-Y₀)) = η (pr Ξ (-Y₁))) :
    ∫ x, G x * (if ‖LastRowAsColumn x - Y₀‖ ≤ ‖t‖ then 1 else 0) ∂muM μ (m + 1) (m + 1) = ∫ x, G x * (if ‖LastRowAsColumn x - Y₁‖ ≤ ‖t‖ then 1 else 0) ∂muM μ (m + 1) (m + 1) := by
  have hV : (((muM μ (m + 1) (m + 1)).real (Metric.closedBall (0 : Mx (m + 1) (v.adicCompletion k)) 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (vol_pos μ zero_lt_one).ne'
  have key : ∀ Y : Mx (m + 1) (v.adicCompletion k), ‖Y‖ ≤ 1 →
      (((muM μ (m + 1) (m + 1)).real (Metric.closedBall (0 : Mx (m + 1) (v.adicCompletion k)) 1) : ℝ) : ℂ) * ∫ x, G x * (if ‖LastRowAsColumn x - Y‖ ≤ ‖t‖ then 1 else 0) ∂muM μ (m + 1) (m + 1) =
      ∫ Ξ, (ib Ξ * η (pr Ξ (-Y))) * ∫ x, G x * η (pr Ξ (LastRowAsColumn x)) ∂muM μ (m + 1) (m + 1) ∂muM μ (m + 1) (m + 1) := by
    intro Y hY
    rw [← fubini_integral_swap_ball_character μ Bs h ht0 ht1 G hper hsup Y hY, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only []
    rw [integral_unitBall_indicator_mul_character μ Bs h]
    split_ifs <;> ring
  apply mul_left_cancel₀ hV
  rw [key Y₀ hY₀, key Y₁ hY₁]
  refine integral_congr_ae (Eventually.of_forall fun Ξ => ?_)
  simp only []
  by_cases i0 : ‖Ξ‖ ≤ 1
  · by_cases hp : ∃ a, ‖Ξ a (Fin.last m)‖ = 1
    · rw [hT Ξ i0 hp, mul_zero, mul_zero]
    · push Not at hp
      rw [hYY Ξ i0 fun a => lt_of_le_of_ne ((nle Ξ zero_le_one).1 i0 a _) (hp a)]
  · simp [ib, i0]
end

end GeneralLinearForms.Proofs₂.LocalLevelDrop
