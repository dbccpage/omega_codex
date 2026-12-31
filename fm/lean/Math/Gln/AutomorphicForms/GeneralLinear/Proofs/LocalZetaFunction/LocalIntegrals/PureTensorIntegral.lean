import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.EisensteinFactorization

open MeasureTheory Set

namespace GeneralLinearForms.Proofs₂.LocalZetaProductAtPlace

theorem pure {W V : Type*} [AddCommGroup W] [AddCommGroup V] [MeasurableSpace W] [MeasurableSpace V]
    [MeasurableAdd₂ W] [MeasurableAdd₂ V] [MeasurableNeg V] (m : Measure W) (n : Measure V) [SFinite m] [SFinite n]
    [m.IsAddLeftInvariant] [n.IsAddLeftInvariant] (P : W → V) (E : V → W) (hP : Measurable P) (hE : Measurable E)
    (hPE : ∀ X y, P (E y + X) = y + P X) (Gf : W → ℂ) (hG : ∀ X y, Gf (E y + X) = Gf X) (θ : V → ℂ) (O : Set V)
    (hOm : MeasurableSet O) (hOf : n O ≠ ⊤) (hOn : ∀ y, -y ∈ O ↔ y ∈ O)
    (hF : Integrable (fun X => θ (P X) * Gf X) m) :
    (∫ X, θ (P X) * Gf X ∂m) * ((n O).toReal : ℂ) = (∫ X, O.indicator (fun _ => (1 : ℂ)) (P X) * Gf X ∂m) * ∫ y, θ y ∂n := by
  set A : W × V → ℂ := fun p => (θ (P p.1) * Gf p.1) * O.indicator (fun _ => (1 : ℂ)) p.2 with hAd
  have hO : Integrable (O.indicator (fun _ => (1 : ℂ))) n :=
    (integrable_indicator_iff hOm).2 (integrableOn_const (by exact hOf))
  have hA : Integrable A (m.prod n) := hF.mul_prod hO
  have h1 : MeasurePreserving (fun p : W × V => (p.1, -P p.1 + p.2)) (m.prod n) (m.prod n) :=
    (MeasurePreserving.id m).skew_product (g := fun X y => -P X + y)
      ((hP.comp measurable_fst).neg.add measurable_snd)
      (Filter.Eventually.of_forall fun X => (measurePreserving_add_left n _).map_eq)
  have h2' : MeasurePreserving (fun p : V × W => (p.1, E p.1 + p.2)) (n.prod m) (n.prod m) :=
    (MeasurePreserving.id n).skew_product (g := fun y X => E y + X)
      ((hE.comp measurable_fst).add measurable_snd)
      (Filter.Eventually.of_forall fun y => (measurePreserving_add_left m _).map_eq)
  have h2 := (Measure.measurePreserving_swap (μ := n) (ν := m)).comp (h2'.comp (Measure.measurePreserving_swap (μ := m) (ν := n)))
  have hS := h1.comp (h2.comp h1)
  have e1 : ∫ p, A p ∂(m.prod n) = (∫ X, θ (P X) * Gf X ∂m) * ((n O).toReal : ℂ) := by
    rw [hAd]
    refine (integral_prod_mul (fun X => θ (P X) * Gf X) (O.indicator (fun _ => (1 : ℂ)))).trans ?_
    rw [integral_indicator hOm]
    simp [Measure.real]
  have e2 := integral_map hS.measurable.aemeasurable (f := A) (by rw [hS.map_eq]; exact hA.aestronglyMeasurable)
  rw [hS.map_eq] at e2
  rw [← e1, e2, ← integral_prod_mul (fun X => O.indicator (fun _ => (1 : ℂ)) (P X) * Gf X) θ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  obtain ⟨X, y⟩ := p
  have e3 : P (E (-P X + y) + X) = y := by rw [hPE]; abel
  have e4 : -y + (-P X + y) = -P X := by abel
  simp only [hAd, Function.comp, Prod.swap, e3, hG, e4]
  have e5 : O.indicator (fun _ => (1 : ℂ)) (-P X) = O.indicator (fun _ => (1 : ℂ)) (P X) := by
    by_cases h : P X ∈ O
    · rw [indicator_of_mem h, indicator_of_mem ((hOn _).2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h ((hOn _).1 h'))]
  rw [e5]; ring

end GeneralLinearForms.Proofs₂.LocalZetaProductAtPlace
