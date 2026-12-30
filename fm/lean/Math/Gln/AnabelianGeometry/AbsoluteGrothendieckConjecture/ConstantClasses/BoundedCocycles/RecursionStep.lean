import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.Averaging
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.SubgroupCoboundary
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.CoefficientBound

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
open PowerSeries
noncomputable section

variable {K Γ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [Group Γ]
  [MulSemiringAction Γ K] {m : ℕ}

def ccInv (c : Γ → Matrix (Fin m) (Fin m) (PowerSeries K)) (A M ρ : ℝ) (k : ℕ)
    (g : Matrix (Fin m) (Fin m) (PowerSeries K)) : Prop :=
  g.map constantCoeff = 1 ∧ (∀ i l j, ‖coeff j (g i l)‖ * ρ ^ j ≤ (A * M) ^ j) ∧
    (∀ i l j, k ≤ j → coeff j (g i l) = 0) ∧ ∀ σ, matrixModXPow k (c σ * ccS σ g) g

theorem cc_step {k : ℕ} (hk : 1 ≤ k) (c : Γ → Matrix (Fin m) (Fin m) (PowerSeries K)) (A M ρ : ℝ)
    (hA : 1 ≤ A) (hM : 1 ≤ M) (hρ : 0 < ρ) (hAx : AbsoluteGrothendieck.ConstantClassPlane.AxLemmaProperty K Γ A)
    (hiso : ∀ (σ : Γ) (a : K), ‖σ • a‖ = ‖a‖)
    (hcb : ∀ σ i k j, ‖coeff j (c σ i k)‖ * ρ ^ j ≤ M) (hc0 : ∀ σ, (c σ).map constantCoeff = 1)
    (hcm : ∀ σ τ, c (σ * τ) = c σ * ccS σ (c τ))
    (hJ : ∃ (H : Subgroup Γ) (gh : Matrix (Fin m) (Fin m) (PowerSeries K)), H.FiniteIndex ∧
      (gh.map constantCoeff).det ≠ 0 ∧ ∀ σ ∈ H, matrixModXPow (k + 1) (c σ * ccS σ gh) gh)
    (g : Matrix (Fin m) (Fin m) (PowerSeries K)) (hg : ccInv c A M ρ k g) :
    ∃ g', ccInv c A M ρ (k + 1) g' ∧ matrixModXPow k g' g := by
  obtain ⟨h0, hgb, hgz, hgm⟩ := hg
  have hgk : g.map (coeff k) = 0 := by ext i l; simp [hgz i l k le_rfl]
  obtain ⟨H, gh, hHf, hdet, hHm⟩ := hJ
  obtain ⟨D1, hD1⟩ := nextCoeffCocycle_coboundary_on_subgroup c hc0 g hgk hgm H gh hdet hHm
  have hav : ∀ i l, ∃ d : K, ∀ σ, ccB c g k σ i l = d - σ • d := fun i l =>
    coboundary_of_coboundary_on_finiteIndex₂ (fun σ => ccB c g k σ i l)
      (fun σ τ => by
        have := coefficientCocycle_mul c hc0 hcm g hgk hgm σ τ
        have := congrFun (congrFun this i) l
        simpa using this)
      H hHf (D1 i l)
      (fun σ hσ => by
        have := congrFun (congrFun (hD1 σ hσ) i) l
        simpa using this)
  choose D0 hD0 using hav
  have hax : ∀ i l, ∃ c0 : K, (∀ σ : Γ, σ • c0 = c0) ∧
      ‖D0 i l - c0‖ ≤ A * (M * (A * M) ^ (k - 1) / ρ ^ k) := fun i l =>
    hAx (D0 i l) _ (fun σ => by
      have e : σ • D0 i l - D0 i l = - ccB c g k σ i l := by rw [hD0 i l σ]; ring
      rw [e, norm_neg]
      exact norm_nextCoeffCocycle_le hk c A M ρ hA hM hρ hiso hcb g hgb (fun i l => hgz i l k le_rfl) σ i l)
  choose c0 hyp374 hc0b using hax
  set D : Matrix (Fin m) (Fin m) K := Matrix.of fun i l => D0 i l - c0 i l with hDdef
  have hD : ∀ σ i l, ccB c g k σ i l + σ • D i l = D i l := by
    intro σ i l; simp only [hDdef, Matrix.of_apply, smul_sub, hyp374, hD0 i l σ]; ring
  set Mo : Matrix (Fin m) (Fin m) (PowerSeries K) := Matrix.of fun i l => monomial k (D i l) with hMo
  have hMc : ∀ i l j, coeff j (Mo i l) = if j = k then D i l else 0 := by
    intro i l j; simp [hMo, PowerSeries.coeff_monomial]
  have hMo0 : matrixModXPow k Mo 0 := by
    rw [matrixModXPow_iff]; intro i l j hj; rw [hMc, if_neg (by omega)]; simp
  have hgg : matrixModXPow k (g + Mo) g := by
    intro i l; simpa using hMo0 i l
  refine ⟨g + Mo, ⟨?_, ?_, ?_, ?_⟩, hgg⟩
  · ext i l
    have h1 := congrFun (congrFun h0 i) l
    simp only [Matrix.map_apply, Matrix.add_apply, map_add] at h1 ⊢
    rw [h1, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hMc, if_neg (by omega), add_zero]
  · intro i l j
    rw [Matrix.add_apply, map_add, hMc]
    by_cases hj : j = k
    · subst hj
      rw [if_pos rfl, hgz i l j le_rfl, zero_add]
      have h2 := hc0b i l
      have hpos : 0 < ρ ^ j := by positivity
      have e : (A * M) ^ j = A * (M * (A * M) ^ (j - 1)) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        ring
      rw [e, ← le_div_iff₀ hpos]
      simpa [hDdef, mul_div_assoc] using h2
    · rw [if_neg hj, add_zero]; exact hgb i l j
  · intro i l j hj
    rw [Matrix.add_apply, map_add, hMc, if_neg (by omega), hgz i l j (by omega), add_zero]
  · intro σ
    rw [matrixModXPow_iff]
    intro i l j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · have h1 : matrixModXPow k (c σ * ccS σ (g + Mo)) (g + Mo) :=
        matrixModXPow_trans (matrixModXPow_mul_left (c σ) (matrixModXPow_map _ hgg)) (matrixModXPow_trans (hgm σ) (matrixModXPow_symm hgg))
      exact matrixModXPow_iff.mp h1 i l j hj
    · subst hj
      have e := congrFun (congrFun (cc_L σ (c σ) g Mo (hc0 σ) hMo0) i) l
      simp only [Matrix.map_apply, Matrix.add_apply] at e
      rw [e, hMc, if_pos rfl, Matrix.add_apply, map_add, hMc, if_pos rfl, hgz i l j le_rfl, zero_add]
      exact hD σ i l

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
