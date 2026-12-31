import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowBlockMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstRowIntegral₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity

section gen
variable {K : Type} [NormedField K] [IsUltrametricDist K] {m : ℕ}

theorem um {a b : K} {R : ℝ} (hb : ‖b‖ ≤ R) : ‖a + b‖ ≤ R ↔ ‖a‖ ≤ R :=
  ⟨fun h => by
    have := IsUltrametricDist.norm_add_le_max (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at this
    exact this.trans (max_le h hb), fun h => (IsUltrametricDist.norm_add_le_max a b).trans (max_le h hb)⟩

theorem norm_add_le_iff_of_norm_le₂ {a b : Fin m → K} {R : ℝ} (R0 : 0 ≤ R) (hb : ‖b‖ ≤ R) : ‖a + b‖ ≤ R ↔ ‖a‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg R0, pi_norm_le_iff_of_nonneg R0]
  exact forall_congr' fun j => um ((norm_le_pi_norm b j).trans hb)

theorem dl (r u : Fin m → K) {B : ℝ} (B0 : 0 ≤ B) (h : ∀ j, ‖r j * u j‖ ≤ B) : ‖r ⬝ᵥ u‖ ≤ B :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg B0 fun j _ => h j

theorem shrink {ρ R : ℝ} (hx : ∀ x₀ : K, ρ < ‖x₀‖ → ∃ x₁ : K, ρ < ‖x₁‖ ∧ ‖x₁‖ ≤ R) (ρ0 : 0 < ρ) (w s : K) (hs : ‖s‖ ≤ R) (hsu : ρ < ‖s * w‖) :
    ∃ s₁ : K, ‖s₁‖ ≤ R ∧ ρ < ‖s₁ * w‖ ∧ ‖s₁ * w‖ ≤ R := by
  by_cases hc : ‖s * w‖ ≤ R
  · exact ⟨s, hs, hsu, hc⟩
  · obtain ⟨x₁, h1, h2⟩ := hx _ hsu
    have hw : w ≠ 0 := by
      rintro rfl
      rw [mul_zero, norm_zero] at hsu; linarith
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
    refine ⟨x₁ / w, ?_, by rwa [div_mul_cancel₀ _ hw], by rwa [div_mul_cancel₀ _ hw]⟩
    rw [norm_div, div_le_iff₀ hw']
    rw [norm_mul] at hc
    nlinarith [mul_le_mul_of_nonneg_right hs hw'.le]
end gen

theorem main : GodementJacquet.AdicCompletionProperMeasure → AdelicAnalysis.St_bas → CharacterIntegralTruncatedRow := by
  intro hlc hb k _ _ v μ _ m χ ρ h
  have pS : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have ul : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => (((hb k).nrm v x).2.2 y).2
  have key : ∀ R : ℝ, ρ ≤ R → (∀ x₀ : v.adicCompletion k, ρ < ‖x₀‖ → ∃ x₁ : v.adicCompletion k, ρ < ‖x₁‖ ∧ ‖x₁‖ ≤ R) →
      ∀ (τ : v.adicCompletion k) (u : Fin m → v.adicCompletion k),
      ∫ r : Fin m → v.adicCompletion k, (if ‖τ + r ⬝ᵥ u‖ ≤ R ∧ ‖r‖ ≤ R then χ (r ⬝ᵥ u) else 0) ∂(Measure.pi fun _ => μ) =
        if (∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ) ∧ ‖τ‖ ≤ R then (((Measure.pi fun _ : Fin m => μ) {r | ‖r‖ ≤ R}).toReal : ℂ) else 0 := by
    intro R hR hx τ u
    have R0 : 0 ≤ R := h.pos.le.trans hR
    by_cases hP : ∀ j s, ‖s‖ ≤ R → ‖s * u j‖ ≤ ρ
    · have e : (fun r : Fin m → v.adicCompletion k => if ‖τ + r ⬝ᵥ u‖ ≤ R ∧ ‖r‖ ≤ R then χ (r ⬝ᵥ u) else 0) =
          {r : Fin m → v.adicCompletion k | ‖r‖ ≤ R}.indicator fun _ => if ‖τ‖ ≤ R then (1 : ℂ) else 0 := by
        funext r
        by_cases hr : ‖r‖ ≤ R
        · have d : ‖r ⬝ᵥ u‖ ≤ ρ := dl r u h.pos.le fun j => hP j (r j) ((norm_le_pi_norm r j).trans hr)
          simp [hr, um (d.trans hR), h.one _ d, Set.indicator]
        · simp [hr, Set.indicator]
      rw [e, integral_indicator_const _ (isClosed_le continuous_norm continuous_const).measurableSet]
      by_cases hτ : ‖τ‖ ≤ R
      · rw [if_pos hτ, if_pos ⟨hP, hτ⟩, Complex.real_smul, mul_one]; rfl
      · rw [if_neg hτ, if_neg fun c => hτ c.2, smul_zero]
    · rw [if_neg fun c => hP c.1]
      push Not at hP
      obtain ⟨j, s, hs, hsu⟩ := hP
      obtain ⟨s₁, a1, a2, a3⟩ := shrink hx h.pos (u j) s hs hsu
      obtain ⟨y, hy, hne⟩ := h.non _ a2
      set z : Fin m → v.adicCompletion k := Pi.single j (s₁ * y) with hz
      have zu : z ⬝ᵥ u = s₁ * u j * y := by rw [hz, single_dotProduct]; ring
      have z1 : ‖z‖ ≤ R := by
        rw [pi_norm_le_iff_of_nonneg R0]
        intro a
        by_cases ha : a = j
        · subst ha
          rw [hz, Pi.single_eq_same, norm_mul]
          exact (mul_le_mul a1 hy (norm_nonneg _) R0).trans (by rw [mul_one])
        · rw [hz, Pi.single_eq_of_ne ha, norm_zero]; exact R0
      have z2 : ‖z ⬝ᵥ u‖ ≤ R := by
        rw [zu, norm_mul]
        exact (mul_le_mul a3 hy (norm_nonneg _) R0).trans (by rw [mul_one])
      have i0 : (Measure.pi fun _ : Fin m => μ).IsAddLeftInvariant := inferInstance
      have tr := integral_add_left_eq_self (μ := Measure.pi fun _ : Fin m => μ)
        (fun r : Fin m → v.adicCompletion k => if ‖τ + r ⬝ᵥ u‖ ≤ R ∧ ‖r‖ ≤ R then χ (r ⬝ᵥ u) else 0) z
      have e : (fun r : Fin m → v.adicCompletion k => if ‖τ + (z + r) ⬝ᵥ u‖ ≤ R ∧ ‖z + r‖ ≤ R then χ ((z + r) ⬝ᵥ u) else 0) =
          fun r => χ (z ⬝ᵥ u) * if ‖τ + r ⬝ᵥ u‖ ≤ R ∧ ‖r‖ ≤ R then χ (r ⬝ᵥ u) else 0 := by
        funext r
        have c1 : ‖z + r‖ ≤ R ↔ ‖r‖ ≤ R := by rw [add_comm, norm_add_le_iff_of_norm_le₂ R0 z1]
        have c2 : ‖τ + (z + r) ⬝ᵥ u‖ ≤ R ↔ ‖τ + r ⬝ᵥ u‖ ≤ R := by rw [add_dotProduct, add_comm (z ⬝ᵥ u), ← add_assoc, um z2]
        simp only [c1, c2]
        rw [add_dotProduct, h.add]
        split_ifs <;> simp
      rw [e, integral_const_mul] at tr
      have : (χ (z ⬝ᵥ u) - 1) * ∫ r : Fin m → v.adicCompletion k, (if ‖τ + r ⬝ᵥ u‖ ≤ R ∧ ‖r‖ ≤ R then χ (r ⬝ᵥ u) else 0) ∂(Measure.pi fun _ => μ) = 0 := by
        rw [sub_mul, tr, one_mul, sub_self]
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (by rw [zu]; exact hne))
  by_cases hx : ∃ x₀ : v.adicCompletion k, ρ < ‖x₀‖
  · obtain ⟨x₀, hx₀⟩ := hx
    filter_upwards [eventually_ge_atTop ρ, eventually_ge_atTop ‖x₀‖] with R h1 h2
    exact key R h1 fun _ _ => ⟨x₀, hx₀, h2⟩
  · filter_upwards [eventually_ge_atTop ρ] with R h1
    exact key R h1 fun x hx' => absurd ⟨x, hx'⟩ hx

end GeneralLinearForms.Proofs₂.FirstRowIntegral₂
