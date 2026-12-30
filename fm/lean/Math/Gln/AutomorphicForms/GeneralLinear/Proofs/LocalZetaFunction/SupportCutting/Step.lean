import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.Vanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SupportCuttingStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis

theorem main : AdelicAnalysis.St_bas → ReductionTheory.St_mat → LastRowUnipotentIdentity → St_cs1 := by
  intro hb _ h0 k _ _ v n j χ ρ t ε hχ hj0 hjn ht hε
  have hB := hb k
  have hj : j < n + 1 := by omega
  have := proper hB v
  obtain ⟨s, hs0, hs⟩ := small v (1 / ρ) (by have := hχ.pos; positivity)
  have hsp := norm_pos_iff.2 hs0
  have hx : ρ < ‖s⁻¹‖ := by
    rw [norm_inv, lt_inv_comm₀ hχ.pos hsp]; simpa using hs
  obtain ⟨y₀, hy₀, hτ⟩ := hχ.non _ hx
  obtain ⟨ε₁, hε₁⟩ : ∃ e, e = min ε (1 / 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε₁ := by rw [hε₁]; exact lt_min hε (by norm_num)
  have hεh : ε₁ ≤ 1 / 2 := by rw [hε₁]; exact min_le_right _ _
  have hεε : ε₁ ≤ ε := by rw [hε₁]; exact min_le_left _ _
  obtain ⟨A, hAd⟩ : ∃ A, A = max 1 (‖s⁻¹‖ / ε₁) := ⟨_, rfl⟩
  have hA : 1 ≤ A := by rw [hAd]; exact le_max_left _ _
  have hA0 : 0 < A := by linarith
  have hτA : ‖s⁻¹ * y₀‖ ≤ A * ε₁ := by
    have h1 : ‖s⁻¹‖ / ε₁ ≤ A := by rw [hAd]; exact le_max_right _ _
    rw [div_le_iff₀ hε0] at h1
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy₀).trans h1
  obtain ⟨r, hrd⟩ : ∃ r, r = min (min ‖t‖ 1) ρ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrd]; exact lt_min (lt_min (norm_pos_iff.2 ht) one_pos) hχ.pos
  have hrt : r ≤ ‖t‖ := by rw [hrd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := by rw [hrd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hrρ : r ≤ ρ := by rw [hrd]; exact min_le_right _ _
  obtain ⟨t', ht'0, ht'⟩ := small v (r / (A * A)) (by positivity)
  have ht'A : A * ‖t'‖ * A ≤ r := by
    rw [lt_div_iff₀ (by positivity)] at ht'
    nlinarith
  obtain ⟨T, hTn, hTB, hTs⟩ := avg (bal (n + 1) (v.adicCompletion k) r hr0.le) (bal (n + 1) (v.adicCompletion k) A hA0.le)
    (fun z hz b => (hz b).trans (hr1.trans hA)) (finite_image_mk_bal A r hA0.le hr0)
  have hε' : 0 < ε₁ * r / (A * A) := by positivity
  have hcard : (T.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hTn).ne'
  refine ⟨mm j hj χ T, t', ε₁ * r / (A * A), ht'0, hε', ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨z, _, rfl⟩ := exists_eq_Y_of_mem_support_mm j hj χ T y hy
    refine ⟨Y_uni j z, fun a b hab ha => ?_⟩
    rw [Y_val]; simp [hab, ha]
  · rw [mm_sum_mul_eq_average j hj χ T (fun y => χ (SymmetricFunctions.sup 0 y))]
    have : ∀ z ∈ T, (T.card : ℂ)⁻¹ * χ (- z ⟨j, hj⟩) * χ (SymmetricFunctions.sup 0 (Y j z)) = (T.card : ℂ)⁻¹ := by
      intro z _
      rw [sup_Y j hj0 hj, mul_assoc, chr_neg hχ, mul_one]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  · intro F hU hL hV
    refine ⟨lev hB j hj χ T t t' A hA hTB (ht'A.trans hr1) (ht'A.trans hrt) F hL, ?_⟩
    refine van hB h0 hχ j hj0 hj t _ A r ε₁ _ T F hτ hτA hA hr1 hrt hrρ hεh hε' ?_ ?_ hTB hTs hU hL ?_
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hε0 hA0, mul_pos (mul_pos hε0 hA0) hA0]
    · apply le_of_eq; field_simp
    · rintro g ⟨l, hl, h⟩
      exact hV g ⟨l, hl, fun i hi => (h i hi).trans (mul_le_mul_of_nonneg_right hεε (norm_nonneg _))⟩

end GeneralLinearForms.Proofs₂.SupportCuttingStep
