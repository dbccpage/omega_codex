import Gln.AutomorphicForms.GeneralLinear.Proofs.FunctionalEquationLevel.EntireLocalFactors

open Filter Complex Polynomial
open scoped ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelFunctionalEquation₃
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.FunctionalEquationLevel

theorem prod_diff {ι : Type} (T : Finset ι) (F : ι → ℂ → ℂ) (hd : ∀ i, Differentiable ℂ (F i)) :
    Differentiable ℂ fun s => ∏ i ∈ T, F i s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hd i).mul ih

theorem strip (foq : GeneralLinearForms.ArchimedeanConverse.FiniteOrderInStripsOfMulExpType) {ι : Type} (T : Finset ι) (F : ι → ℂ → ℂ) (hd : ∀ i, Differentiable ℂ (F i))
    (hx : ∀ i, ∃ C : ℝ, ∀ s, ‖F i s‖ ≤ C * Real.exp (C * ‖s‖)) (hn : ∀ i ∈ T, ∃ z, F i z ≠ 0) :
    ∀ X : ℂ → ℂ, Differentiable ℂ X → IsEntireFiniteOrderInStrips (fun s => X s * ∏ i ∈ T, F i s) → IsEntireFiniteOrderInStrips X := by
  classical
  induction T using Finset.induction_on with
  | empty => intro X _ h; simpa using h
  | insert i T hi ih =>
    intro X hX h
    refine ih (fun j hj => hn j (Finset.mem_insert_of_mem hj)) X hX ?_
    refine foq (F i) _ (hd i) (hX.mul (prod_diff T F hd)) (hn i (Finset.mem_insert_self _ _)) (hx i) ?_
    simp only [Finset.prod_insert hi] at h
    convert h using 2
    ring

theorem boundedInStrips_prod {ι : Type} (T : Finset ι) (F : ι → ℂ → ℂ) (h : ∀ i, IsEntireBoundedInStrips (F i)) : IsEntireBoundedInStrips fun s => ∏ i ∈ T, F i s := by
  classical
  refine ⟨prod_diff T F fun i => (h i).1, fun a b => ?_⟩
  induction T using Finset.induction_on with
  | empty => exact ⟨1, fun s _ _ => by simp⟩
  | insert i T hi ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := (h i).2 a b
    refine ⟨C' * C, fun s h1 h2 => ?_⟩
    show ‖∏ j ∈ insert i T, F j s‖ ≤ _
    rw [Finset.prod_insert hi, norm_mul]
    exact mul_le_mul (hC' s h1 h2) (hC s h1 h2) (norm_nonneg _) ((norm_nonneg _).trans (hC' s h1 h2))

theorem core (fo : GeneralLinearForms.ConverseTheoremPreliminaries.FiniteOrderInStripsRules) (foq : GeneralLinearForms.ArchimedeanConverse.FiniteOrderInStripsOfMulExpType) (H J D Dh Pf Qf E E' : ℂ → ℂ) (u b σ : ℝ) (m : ℕ) (c₁ : ℂ) (hσ : 1 ≤ σ)
    (hH : Differentiable ℂ H) (hJ : IsEntireBoundedInStrips J) (hD : Differentiable ℂ D) (hD0 : ∃ s, D s ≠ 0)
    (hDx : ∃ C : ℝ, ∀ s, ‖D s‖ ≤ C * Real.exp (C * ‖s‖)) (hP : Differentiable ℂ Pf) (hQ : IsEntireBoundedInStrips Qf)
    (hE : Differentiable ℂ E) (hE' : Differentiable ℂ E')
    (hPs : ∀ X : ℂ → ℂ, Differentiable ℂ X → IsEntireFiniteOrderInStrips (fun s => X s * Pf s) → IsEntireFiniteOrderInStrips X)
    (h1 : ∀ s : ℂ, σ < s.re → Qf s * J s = Pf s * (H s / (s - 1 - u * I) ^ m) * D s)
    (h2 : ∀ s : ℂ, σ < s.re → J (1 - s) = c₁ * exp (b * s) * conj (H (conj s) / (conj s - 1 - u * I) ^ m) * Dh s)
    (h3 : ∀ s : ℂ, σ < s.re → E (1 - s) * D (1 - s) = E' (1 - s) * Dh s) :
    IsEntireFiniteOrderInStrips H ∧ StandardFunctionalEquationIdentity H u m Pf Qf E E' c₁ b := by
  have hc := cc_diff hH
  have d1 : Differentiable ℂ fun s : ℂ => 1 - s := by fun_prop
  have g1 : ∀ s, Qf s * J s * (s - 1 - u * I) ^ m = Pf s * H s * D s := by
    intro s
    refine congrFun (GeneralLinearForms.Proofs₂.ParameterGodementJacquet.id_right (f := fun s => Qf s * J s * (s - 1 - u * I) ^ m) (g := fun s => Pf s * H s * D s)
      ((hQ.1.mul hJ.1).mul (by fun_prop)) ((hP.mul hH).mul hD) σ fun s hs => ?_) s
    have hne : (s - 1 - u * I) ^ m ≠ 0 := by
      apply pow_ne_zero
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [h1 s hs]
    field_simp
  have g2 : ∀ s, E' (1 - s) * J (1 - s) * (s - 1 + u * I) ^ m = c₁ * exp (b * s) * conj (H (conj s)) * (E (1 - s) * D (1 - s)) := by
    intro s
    refine congrFun (GeneralLinearForms.Proofs₂.ParameterGodementJacquet.id_right (f := fun s => E' (1 - s) * J (1 - s) * (s - 1 + u * I) ^ m)
      (g := fun s => c₁ * exp (b * s) * conj (H (conj s)) * (E (1 - s) * D (1 - s)))
      (((hE'.comp d1).mul (hJ.1.comp d1)).mul (by fun_prop))
      ((((differentiable_const _).mul (by fun_prop)).mul hc).mul ((hE.comp d1).mul (hD.comp d1))) σ fun s hs => ?_) s
    have hne : (s - 1 + u * I) ^ m ≠ 0 := by
      apply pow_ne_zero
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have e : conj (H (conj s) / (conj s - 1 - u * I) ^ m) = conj (H (conj s)) / (s - 1 + u * I) ^ m := by
      simp [sub_neg_eq_add]
    rw [h3 s hs, h2 s hs, e]
    field_simp
  constructor
  · apply hPs H hH
    refine foq D _ hD (hH.mul hP) hD0 hDx ?_
    have : IsEntireFiniteOrderInStrips fun s => Qf s * J s * (s - 1 - u * I) ^ m := by
      have a1 := fo.1 _ _ (fo.1 _ _ (FO_of_BS hQ) (FO_of_BS hJ)) (finiteOrder_pow₂ fo (FO_sub_const (1 + u * I)) m)
      convert a1 using 2 with s
      simp [sub_sub]
    convert this using 2 with s
    rw [g1 s]; ring
  · intro s
    have k2 := g2 (1 - s)
    rw [sub_sub_cancel, show (1 - s - 1 + u * I : ℂ) = u * I - s by ring] at k2
    have k1 := g1 s
    have hz := GeneralLinearForms.Proofs₂.ParameterQuadraticCharacter.cancel (f := D)
      (g := fun s => Pf s * H s * E' s * (u * I - s) ^ m - c₁ * exp (b * (1 - s)) * Qf s * conj (H (conj (1 - s))) * E s * (s - 1 - u * I) ^ m)
      hD ?_ hD0 ?_ s
    · exact sub_eq_zero.mp hz
    · refine (((hP.mul hH).mul hE').mul (by fun_prop)).sub ?_
      exact ((((((differentiable_const _).mul (by fun_prop)).mul hQ.1).mul (hc.comp d1)).mul hE).mul (by fun_prop))
    · intro s
      have k2 := g2 (1 - s)
      rw [sub_sub_cancel, show (1 - s - 1 + u * I : ℂ) = u * I - s by ring] at k2
      have k1 := g1 s
      linear_combination (-(E' s * (u * I - s) ^ m)) * k1 + (Qf s * (s - 1 - u * I) ^ m) * k2

end GeneralLinearForms.Proofs₂.LevelFunctionalEquation₃
