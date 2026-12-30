import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.WeightedNormBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBootstrapBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem weakSolution_iterate_convolution (der : ArchimedeanBounds.St_der) (cps : ArchimedeanBounds.CapelliOperatorSmoothEquivariant) (wk : ArchimedeanBounds.WeakInfinitesimalCharacterTranslates) (ν : Measure (GL (Fin n) 𝕜)) (hν : IsBiInvariantHaarMeasure ν) (l) (α) (hα : IsTestFunction₂ α) (w) (h : IsWeakWhittakerFunction ν l w) (k : ℕ) :
    IsWeakWhittakerFunction ν l ((cj ν (MonoidHom.id _) α)^[k] w) := by
  letI : MeasurableSpace 𝕜 := borel _
  have : BorelSpace 𝕜 := ⟨rfl⟩
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(cps 𝕜 _ [] _ ((der 𝕜 _ ν _ hν hα).1 _ ih.1)).1, whittakerType_convolution ν α ih.2.1,
      (((wk 𝕜 n ν _ _ _ l hν).2 ih.2.2).2 fun g => ih.1.comp (continuous_const.mul continuous_id)).1 α hα.1⟩

theorem main : ArchimedeanBounds.St_der → ArchimedeanBounds.CapelliOperatorSmoothEquivariant → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → ArchimedeanBounds.St_step → ArchimedeanBounds.ConvolutionImprovesBounds := by
  intro der cps wk step 𝕜 _ m ν l hν hz h
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · refine ⟨0, fun α Y W σ₀ σ hα _ _ _ hW hP Ω hΩ => ?_⟩
    obtain ⟨C, Ω', h', hb⟩ := (der 𝕜 _ ν α hν hα).2 [] Ω hΩ
    obtain ⟨D, hD⟩ := hP Ω' h'
    exact ⟨C * D, fun y t o ho => by
      simpa [bd, AdaptedFunctions.wd] using hb (W y) _ D (hW y).1 (fun o ho => by simpa [bd] using hD y t o ho) o ho⟩
  obtain ⟨lam, hq, hl⟩ := h h0
  refine ⟨4 * m ^ 2 - 1, fun α Y W σ₀ σ hα p0 p1 p2 hW hP => ?_⟩
  have e : 0 < 1 / (4 * (m : ℝ) ^ 2) := by positivity
  have key : ∀ k : ℕ, UniformTorusBound (dd 𝕜) (max σ (σ₀ - (k + 1) * (1 / (4 * m ^ 2)))) fun y => (cj ν (MonoidHom.id _) α)^[2 * (k + 1)] (W y) := by
    intro k
    induction k with
    | zero => exact step 𝕜 m ν lam l α α Y W σ₀ _ h0 hν hq hl hz hα hα.1 p0 (lt_max_of_lt_left p1) (max_lt p2 (by simp only [Nat.cast_zero]; linarith)) (le_max_of_le_right (by simp)) hW hP
    | succ k ih =>
      have a : ∀ j : ℕ, max σ (σ₀ - (j + 1) * (1 / (4 * m ^ 2))) < 1 / 2 := fun j => max_lt p2 (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
      have := step 𝕜 m ν lam l α α Y _ _ _ h0 hν hq hl hz hα hα.1 (a k) (lt_max_of_lt_left p1) (a (k + 1)) (by
        rw [sub_le_iff_le_add, max_le_iff]
        constructor
        · linarith [le_max_left σ (σ₀ - ((k + 1 : ℕ) + 1) * (1 / (4 * m ^ 2)))]
        · have := le_max_right σ (σ₀ - ((k + 1 : ℕ) + 1) * (1 / (4 * m ^ 2)))
          push_cast at this ⊢; linarith) (fun y => weakSolution_iterate_convolution der cps wk ν hν l α hα _ (hW y) _) ih
      simpa only [show 2 * (k + 1 + 1) = 2 * (k + 1) + 1 + 1 by ring, Function.iterate_succ_apply'] using this
  have h1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ h0
  have := key (2 * m ^ 2 - 1)
  rw [max_eq_left, show 2 * (2 * m ^ 2 - 1 + 1) = 4 * m ^ 2 - 1 + 1 by omega] at this
  · exact this
  · have : ((2 * m ^ 2 - 1 : ℕ) : ℝ) + 1 = 2 * m ^ 2 := by exact_mod_cast (by omega : 2 * m ^ 2 - 1 + 1 = 2 * m ^ 2)
    rw [this, show 2 * (m : ℝ) ^ 2 * (1 / (4 * m ^ 2)) = 1 / 2 by field_simp; norm_num]; linarith

end GeneralLinearForms.Proofs₂.ArchimedeanBootstrapBound
