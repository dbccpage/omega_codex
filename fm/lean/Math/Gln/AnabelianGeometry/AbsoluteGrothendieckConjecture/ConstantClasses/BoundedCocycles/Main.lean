import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.RecursionStep

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
open PowerSeries
noncomputable section

theorem cc_main : Coc_Cut := by
  intro K Γ _ _ _ _ _ _ A M ρ m c hA hM hρ hAx hiso hcb hc0 hcm hJ
  have hcm' : ∀ σ τ, c (σ * τ) = c σ * ccS σ (c τ) := fun σ τ => hcm σ τ
  have hJ' : ∀ k : ℕ, ∃ (H : Subgroup Γ) (gh : Matrix (Fin m) (Fin m) (PowerSeries K)), H.FiniteIndex ∧
      (gh.map constantCoeff).det ≠ 0 ∧ ∀ σ ∈ H, matrixModXPow k (c σ * ccS σ gh) gh := by
    intro k
    obtain ⟨H, gh, h1, h2, h3⟩ := hJ k
    refine ⟨H, gh, h1, h2, fun σ hσ => matrixModXPow_iff.mpr fun i l j hj => ?_⟩
    have := h3 σ hσ i l j hj
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    exact this
  have step : ∀ k, 1 ≤ k → ∀ g, ccInv c A M ρ k g → ∃ g', ccInv c A M ρ (k + 1) g' ∧ matrixModXPow k g' g :=
    fun k hk g hg => cc_step hk c A M ρ hA hM hρ hAx hiso hcb hc0 hcm' (hJ' (k + 1)) g hg
  choose! nx hnx1 hnx2 using step
  have base : ccInv c A M ρ 1 (1 : Matrix (Fin m) (Fin m) (PowerSeries K)) := by
    have hAM : 1 ≤ A * M := by nlinarith
    refine ⟨Matrix.map_one _ (map_zero _) (map_one _), ?_, ?_, ?_⟩
    · intro i l j
      rw [Matrix.one_apply]
      split_ifs
      · rw [PowerSeries.coeff_one]
        split_ifs with hj
        · subst hj; simp
        · simp only [norm_zero, zero_mul]; positivity
      · simp only [map_zero, norm_zero, zero_mul]; positivity
    · intro i l j hj
      rw [Matrix.one_apply]
      split_ifs
      · rw [PowerSeries.coeff_one, if_neg (by omega)]
      · simp
    · intro σ
      rw [seriesMatrixAction_one, Matrix.mul_one, matrixModXPow_iff]
      intro i l j hj
      have hj0 : j = 0 := by omega
      subst hj0
      have := congrFun (congrFun (hc0 σ) i) l
      simp only [Matrix.map_apply] at this
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        this]
      have h1 := congrFun (congrFun (Matrix.map_one (constantCoeff (R := K)) (map_zero _) (map_one _) :
        (1 : Matrix (Fin m) (Fin m) (PowerSeries K)).map constantCoeff = 1) i) l
      simp only [Matrix.map_apply] at h1
      exact h1.symm
  let G : ℕ → Matrix (Fin m) (Fin m) (PowerSeries K) := fun n => Nat.rec 1 (fun n g => nx (n + 1) g) n
  have hG : ∀ n, ccInv c A M ρ (n + 1) (G n) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih => exact hnx1 (n + 1) (by omega) (G n) ih
  have hGs : ∀ n, matrixModXPow (n + 1) (G (n + 1)) (G n) := fun n => hnx2 (n + 1) (by omega) (G n) (hG n)
  have hGm : ∀ n d, matrixModXPow (n + 1) (G (n + d)) (G n) := by
    intro n d
    induction d with
    | zero => exact matrixModXPow_refl _ _
    | succ d ih => exact matrixModXPow_trans (matrixModXPow_mono (by omega) (hGs (n + d))) ih
  set g : Matrix (Fin m) (Fin m) (PowerSeries K) :=
    Matrix.of fun i l => PowerSeries.mk fun j => coeff j (G j i l) with hgdef
  have hgc : ∀ i l j, coeff j (g i l) = coeff j (G j i l) := by intro i l j; simp [hgdef]
  have hgG : ∀ n, matrixModXPow (n + 1) g (G n) := by
    intro n
    rw [matrixModXPow_iff]
    intro i l j hj
    rw [hgc]
    have := hGm j (n - j)
    rw [show j + (n - j) = n by omega] at this
    exact (matrixModXPow_iff.mp this i l j (by omega)).symm
  refine ⟨g, ?_, ?_, ?_⟩
  · ext i l
    have := congrFun (congrFun (hG 0).1 i) l
    simp only [Matrix.map_apply] at this ⊢
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hgc,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, this]
  · intro i l j
    rw [hgc]; exact (hG j).2.1 i l j
  · intro σ
    ext i l j
    have h1 : matrixModXPow (j + 1) (c σ * ccS σ g) g :=
      matrixModXPow_trans (matrixModXPow_mul_left (c σ) (matrixModXPow_map _ (hgG j)))
        (matrixModXPow_trans ((hG j).2.2.2 σ) (matrixModXPow_symm (hgG j)))
    exact matrixModXPow_iff.mp h1 i l j (Nat.lt_succ_self j)

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
