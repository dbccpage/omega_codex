import Gln.ForMathlib.Field.Automorphism.Complex
import Gln.ForMathlib.Height.Combination
import Gln.ForMathlib.NumberField.Place.ValuationRing
import Gln.ForMathlib.Valuation.IntegralClosure.Basic
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Real IntermediateField

theorem NumberField.isAlgebraic_and_absLogHeight₁_le {κ : Type} [Finite κ] {z : ℂ} {y : κ → ℂ}
    (hy : ∀ j, IsAlgebraic ℚ (y j)) {i : κ} (one : y i = 1) {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (finite : ∀ (O : ValuationSubring ℂ) s, (∀ j, s * y j ∈ O) → s ^ D * z ∈ O)
    (infinite : ∀ (σ : ℂ ≃+* ℂ) l, (∀ j, log⁺ ‖σ (y j)‖ ≤ l) → ‖σ z‖ ≤ exp (D * l + B)) :
    IsAlgebraic ℚ z ∧ absLogHeight₁ z ≤ D * absLogHeight y + B := by
  have integral : IsIntegral ℚ z := isIntegral_iff_forall_mem_valuationSubring.2 fun O rational ↦ by
    have mem (j) : y j ∈ O := O.map_mem_of_isIntegral (.id ℂ) rational (hy j).isIntegral
    simpa [mem] using finite O 1
  obtain ⟨L, _, mem⟩ : ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L),
      insert z (.range y) ⊆ (L : Set ℂ) :=
    have : FiniteDimensional ℚ (adjoin ℚ (insert z (.range y))) :=
      finiteDimensional_adjoin (by simp [integral, (hy _).isIntegral])
    ⟨_, {}, subset_adjoin ℚ _⟩
  lift z to L using mem (by simp)
  lift y to κ → L using fun j ↦ mem (by simp)
  replace one : y i = 1 := Subtype.ext one
  have local_le (w : Place L) (M) (hM : 1 ≤ M) (le : ∀ j, w.abs (y j) ≤ M) : w.abs z ≤
      exp B ^ w.arch * M ^ D := by
    cases w with
    | infinite v =>
      obtain ⟨σ, extends_v⟩ := Complex.exists_ringEquiv_apply_eq (algebraMap L ℂ) v.embedding
      have norm_eq (a : L) : ‖σ a‖ = v a :=
        (congrArg norm (extends_v a)).trans (v.norm_embedding_eq a)
      have y_le (j) : log⁺ ‖σ (y j)‖ ≤ log M := by
        grw [posLog_eq_log_max_one (norm_nonneg _), max_le hM ((norm_eq _).trans_le (le j))]
      calc v z ≤ exp (D * log M + B) := (norm_eq z).ge.trans (infinite σ _ y_le)
        _ = _ := by simp [exp_add, exp_nat_mul, exp_log (one_pos.trans_le hM), mul_comm (exp B)]
    | finite v =>
      obtain ⟨O, above⟩ := v.exists_valuationSubring_comap_eq (algebraMap L ℂ)
      obtain ⟨j, largest⟩ := have := Nonempty.intro i; Finite.exists_max fun j ↦ O.valuation (y j)
      have pos : 0 < O.valuation (y j) := (largest i).trans_lt' (by simp [one])
      have quotient : (y j : ℂ)⁻¹ ^ D * z ∈ O :=
        finite O _ (by simp [← O.valuation_le_one_iff, inv_mul_le_one₀ pos, largest])
      have z_le : v.valuation L z ≤ v.valuation L (y j ^ D) :=
        (v.valuation_le_iff_of_comap_eq above).1 <| by
        simpa [← O.valuation_le_one_iff, inv_mul_le_one₀ (pow_pos pos D)] using quotient
      grw [(Place.abs_finite_le_iff v).2 z_le, map_pow, le]
      simp
  have affine : absLogHeight y = affineLogHeight y := by
    simp [absLogHeight_eq_affineLogHeight_div (j := i), one]
  rw [absLogHeight₁_coe, absLogHeight_coe, affine, absLogHeight₁_eq_affineLogHeight]
  refine ⟨integral.isAlgebraic, ?_⟩
  grw [affineLogHeight_le_of_forall_place (exp_nonneg B) D fun w M hM le _ ↦ local_le w M hM le,
    posLog_eq_log (by simpa), log_exp]
