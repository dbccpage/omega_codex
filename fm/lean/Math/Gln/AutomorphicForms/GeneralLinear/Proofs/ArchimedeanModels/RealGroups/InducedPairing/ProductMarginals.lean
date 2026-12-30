import Mathlib

open MeasureTheory Filter Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingBound

variable {H : Type} [MeasurableSpace H] {ι : Type} [Fintype ι] (ν : Measure H) [IsProbabilityMeasure ν]

theorem measurePreserving_update_pi (i : ι) : MeasurePreserving (fun p : (ι → H) × H => Function.update p.1 i p.2)
    ((Measure.pi fun _ : ι => ν).prod ν) (Measure.pi fun _ : ι => ν) := by
  have hm : Measurable fun p : (ι → H) × H => Function.update p.1 i p.2 := measurable_update'
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun p : (ι → H) × H => Function.update p.1 i p.2) ⁻¹' (Set.pi Set.univ s) =
      (Set.pi Set.univ (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · have := h j; rw [Function.update_of_ne hj] at this ⊢; exact this
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · have := h1 j; rw [Function.update_of_ne hj] at this ⊢; exact this
  rw [e, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ν (s j)) (Finset.mem_univ i), Function.update_self, measure_univ, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem marg (i : ι) {F G : (ι → H) → ℂ} (hF : Integrable F (Measure.pi fun _ : ι => ν)) (hG : Integrable G (Measure.pi fun _ : ι => ν))
    (h : ∀ o, ∫ y, F (Function.update o i y) ∂ν = ∫ y, G (Function.update o i y) ∂ν) :
    ∫ o, F o ∂(Measure.pi fun _ : ι => ν) = ∫ o, G o ∂(Measure.pi fun _ : ι => ν) := by
  have key : ∀ {F : (ι → H) → ℂ}, Integrable F (Measure.pi fun _ : ι => ν) →
      ∫ o, F o ∂(Measure.pi fun _ : ι => ν) = ∫ o, ∫ y, F (Function.update o i y) ∂ν ∂(Measure.pi fun _ : ι => ν) := by
    intro F hF
    have mp := measurePreserving_update_pi (ι := ι) ν i
    have h1 : Integrable (F ∘ fun p : (ι → H) × H => Function.update p.1 i p.2) ((Measure.pi fun _ : ι => ν).prod ν) :=
      (mp.integrable_comp hF.aestronglyMeasurable).2 hF
    refine Eq.trans ?_ (integral_prod _ h1)
    conv_lhs => rw [← mp.map_eq]
    rw [integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact hF.aestronglyMeasurable)]
    rfl
  rw [key hF, key hG]
  simp_rw [h]

end GeneralLinearForms.Proofs₂.InducedPairingBound
