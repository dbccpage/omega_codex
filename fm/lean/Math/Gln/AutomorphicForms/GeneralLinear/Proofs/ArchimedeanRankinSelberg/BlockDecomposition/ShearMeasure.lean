import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.BlockMeasures

open MeasureTheory Measure
open scoped ENNReal

namespace GeneralLinearForms.Proofs₂.BlockBigCell

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
  (α : Measure A) (β : Measure B) (γ : Measure C) (δ : Measure D) [SFinite α] [SFinite β] [SFinite γ] [SFinite δ]

theorem map_shear_withDensity_eq_prod [AddGroup A] [MeasurableAdd₂ A] [α.IsAddRightInvariant] (T : B → C → A) (hT : Measurable fun q : B × C => T q.1 q.2)
    (S : D → C → C) (hS : Measurable fun q : D × C => S q.1 q.2) (ρ : D → ℝ≥0∞) (hρ : Measurable ρ)
    (h : ∀ᵐ d ∂δ, ρ d • γ.map (S d) = γ) :
    ((α.prod (β.prod (γ.prod δ))).withDensity fun p => ρ p.2.2.2).map
      (fun p => (p.1 + T p.2.1 p.2.2.1, p.2.1, S p.2.2.2 p.2.2.1, p.2.2.2)) = α.prod (β.prod (γ.prod δ)) := by
  have hΦ : Measurable fun p : A × B × C × D => (p.1 + T p.2.1 p.2.2.1, p.2.1, S p.2.2.2 p.2.2.1, p.2.2.2) := by
    have h1 : Measurable fun p : A × B × C × D => T p.2.1 p.2.2.1 :=
      hT.comp (f := fun p : A × B × C × D => (p.2.1, p.2.2.1)) (by fun_prop)
    have h2 : Measurable fun p : A × B × C × D => S p.2.2.2 p.2.2.1 :=
      hS.comp (f := fun p : A × B × C × D => (p.2.2.2, p.2.2.1)) (by fun_prop)
    fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hρ' : Measurable fun p : A × B × C × D => ρ p.2.2.2 := by fun_prop
  rw [lintegral_map hf hΦ]
  refine (lintegral_withDensity_eq_lintegral_mul _ hρ' (hf.comp hΦ)).trans ?_
  rw [lintegral_prod_symm _ (hρ'.mul (hf.comp hΦ)).aemeasurable, lintegral_prod_symm f hf.aemeasurable]
  set G : B × C × D → ℝ≥0∞ := fun r => ∫⁻ a, f (a, r) ∂α with hG
  have hGm : Measurable G := hf.lintegral_prod_left'
  have e1 : ∀ q : B × C × D, ∫⁻ a, ((fun p : A × B × C × D => ρ p.2.2.2) * (f ∘ fun p : A × B × C × D =>
      (p.1 + T p.2.1 p.2.2.1, p.2.1, S p.2.2.2 p.2.2.1, p.2.2.2))) (a, q) ∂α = ρ q.2.2 * G (q.1, S q.2.2 q.2.1, q.2.2) := by
    intro q
    simp only [Pi.mul_apply, Function.comp]
    rw [lintegral_const_mul _ (by
      exact hf.comp (f := fun a : A => (a + T q.1 q.2.1, q.1, S q.2.2 q.2.1, q.2.2)) (by fun_prop))]
    congr 1
    exact lintegral_add_right_eq_self (fun a => f (a, q.1, S q.2.2 q.2.1, q.2.2)) _
  simp only [e1]
  have hm : Measurable fun q : B × C × D => ρ q.2.2 * G (q.1, S q.2.2 q.2.1, q.2.2) := by
    have h2 : Measurable fun p : B × C × D => S p.2.2 p.2.1 :=
      hS.comp (f := fun p : B × C × D => (p.2.2, p.2.1)) (by fun_prop)
    exact (by fun_prop : Measurable fun q : B × C × D => ρ q.2.2).mul (hGm.comp (by fun_prop))
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hGm.aemeasurable]
  refine lintegral_congr fun b => ?_
  refine (lintegral_prod_symm _ (hm.comp (f := fun r : C × D => (b, r)) (by fun_prop)).aemeasurable).trans
    (Eq.trans ?_ (lintegral_prod_symm _ (hGm.comp (f := fun r : C × D => (b, r)) (by fun_prop)).aemeasurable).symm)
  refine lintegral_congr_ae ?_
  filter_upwards [h] with d hd
  have hSd : Measurable (S d) := hS.comp (f := fun c : C => (d, c)) (by fun_prop)
  have hGd : Measurable fun c : C => G (b, c, d) := hGm.comp (by fun_prop)
  show ∫⁻ c, ρ d * G (b, S d c, d) ∂γ = ∫⁻ c, G (b, c, d) ∂γ
  refine (lintegral_const_mul _ (hGd.comp hSd)).trans ?_
  conv_rhs => rw [← hd]
  rw [lintegral_smul_measure, lintegral_map hGd hSd]; rfl

theorem absR [AddGroup D] [MeasurableAdd₂ D] [δ.IsAddRightInvariant] (T : B → C → D) (hT : Measurable fun q : B × C => T q.1 q.2)
    (S : A → C → C) (hS : Measurable fun q : A × C => S q.1 q.2) (ρ : A → ℝ≥0∞) (hρ : Measurable ρ)
    (h : ∀ᵐ a ∂α, ρ a • γ.map (S a) = γ) :
    ((α.prod (β.prod (γ.prod δ))).withDensity fun p => ρ p.1).map
      (fun p => (p.1, p.2.1, S p.1 p.2.2.1, p.2.2.2 + T p.2.1 p.2.2.1)) = α.prod (β.prod (γ.prod δ)) := by
  have hΦ : Measurable fun p : A × B × C × D => (p.1, p.2.1, S p.1 p.2.2.1, p.2.2.2 + T p.2.1 p.2.2.1) := by
    have h1 : Measurable fun p : A × B × C × D => T p.2.1 p.2.2.1 :=
      hT.comp (f := fun p : A × B × C × D => (p.2.1, p.2.2.1)) (by fun_prop)
    have h2 : Measurable fun p : A × B × C × D => S p.1 p.2.2.1 :=
      hS.comp (f := fun p : A × B × C × D => (p.1, p.2.2.1)) (by fun_prop)
    fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hρ' : Measurable fun p : A × B × C × D => ρ p.1 := by fun_prop
  rw [lintegral_map hf hΦ]
  refine (lintegral_withDensity_eq_lintegral_mul _ hρ' (hf.comp hΦ)).trans ?_
  have hm := hρ'.mul (hf.comp hΦ)
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod f hf.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with a ha
  refine (lintegral_prod _ (hm.comp (f := fun r : B × C × D => (a, r)) (by fun_prop)).aemeasurable).trans
    (Eq.trans ?_ (lintegral_prod _ (hf.comp (f := fun r : B × C × D => (a, r)) (by fun_prop)).aemeasurable).symm)
  refine lintegral_congr fun b => ?_
  refine (lintegral_prod _ (hm.comp (f := fun r : C × D => (a, b, r)) (by fun_prop)).aemeasurable).trans
    (Eq.trans ?_ (lintegral_prod _ (hf.comp (f := fun r : C × D => (a, b, r)) (by fun_prop)).aemeasurable).symm)
  set G : C → ℝ≥0∞ := fun c => ∫⁻ d, f (a, b, c, d) ∂δ with hG
  have hGm : Measurable G :=
    (hf.comp (f := fun r : C × D => (a, b, r)) (by fun_prop)).lintegral_prod_right'
  have hSa : Measurable (S a) := hS.comp (f := fun c : C => (a, c)) (by fun_prop)
  have e1 : ∀ c : C, ∫⁻ d, ((fun p : A × B × C × D => ρ p.1) * (f ∘ fun p : A × B × C × D =>
      (p.1, p.2.1, S p.1 p.2.2.1, p.2.2.2 + T p.2.1 p.2.2.1))) (a, b, c, d) ∂δ = ρ a * G (S a c) := by
    intro c
    simp only [Pi.mul_apply, Function.comp]
    rw [lintegral_const_mul _ (by
      exact hf.comp (f := fun d : D => (a, b, S a c, d + T b c)) (by fun_prop))]
    congr 1
    exact lintegral_add_right_eq_self (fun d => f (a, b, S a c, d)) _
  refine (lintegral_congr e1).trans ?_
  show _ = ∫⁻ c, G c ∂γ
  refine (lintegral_const_mul _ (hGm.comp hSa)).trans ?_
  conv_rhs => rw [← ha]
  rw [lintegral_smul_measure, lintegral_map hGm hSa]; rfl

end GeneralLinearForms.Proofs₂.BlockBigCell
