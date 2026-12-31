import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.ValueOfUnit

noncomputable section

open Classical Polynomial

namespace PadicSections.G.ThetaVarieties

theorem isAlgebraic_of_coeff_mem_of_aeval_eq_zero {R Ω : Type} [Field R] [Field Ω] [Algebra R Ω] (S : IntermediateField R Ω)
    {p : Polynomial Ω} (hS : ∀ j, p.coeff j ∈ S) (hp : p ≠ 0) {a : Ω} (ha : aeval a p = 0) :
    IsAlgebraic S a := by
  have hl : p ∈ Polynomial.lifts (algebraMap S Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hS n⟩, rfl⟩
  obtain ⟨q, hq⟩ := Polynomial.mem_lifts p |>.1 hl
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    apply hp
    rw [← hq, Polynomial.map_zero]
  · rw [← Polynomial.aeval_map_algebraMap Ω a q, hq, ha]

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem const_mem_place (V : C.CurvePlace₂) (a : Ω) : algebraMap Ω C.F a ∈ V.1 := V.2.1 a

theorem placeValue_aeval (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {t : C.F}
    (ht : t ∈ V.1) (p : Polynomial Ω) :
    aeval t p ∈ V.1 ∧ C.vl V (aeval t p) = aeval (C.vl V t) p := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ⟨C.const_mem_place V a, C.placeValue_algebraMap₂ hF hΩ V a⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨V.1.add_mem _ _ hp.1 hq.1, by rw [C.placeValue_add₂ hF hΩ V hp.1 hq.1, hp.2, hq.2]⟩
  | monomial n a h =>
    have e1 : (Polynomial.C a * X ^ (n + 1) : Polynomial Ω) = (Polynomial.C a * X ^ n) * X := by ring
    have e2 : aeval t (Polynomial.C a * X ^ n * X) = aeval t (Polynomial.C a * X ^ n) * t := by
      rw [map_mul _ (Polynomial.C a * X ^ n) X, aeval_X]
    have e3 : aeval (C.vl V t) (Polynomial.C a * X ^ n * X) =
        aeval (C.vl V t) (Polynomial.C a * X ^ n) * C.vl V t := by
      rw [map_mul _ (Polynomial.C a * X ^ n) X, aeval_X]
    rw [e1, e2, e3]
    exact ⟨V.1.mul_mem _ _ h.1 ht, by rw [C.placeValue_mul₃ hF hΩ V h.1 ht, h.2]⟩

theorem placeValue_sum (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {ι' : Type}
    (s : Finset ι') (g : ι' → C.F) (hg : ∀ i ∈ s, g i ∈ V.1) :
    (∑ i ∈ s, g i) ∈ V.1 ∧ C.vl V (∑ i ∈ s, g i) = ∑ i ∈ s, C.vl V (g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨V.1.zero_mem, C.placeValue_zero hF hΩ V⟩
  | insert j s hj ih =>
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hj' := hg j (Finset.mem_insert_self j s)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨V.1.add_mem _ _ hj' ih'.1, by rw [C.placeValue_add₂ hF hΩ V hj' ih'.1, ih'.2]⟩

theorem placeValue_pow₂ (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f : C.F}
    (hf : f ∈ V.1) (n : ℕ) : f ^ n ∈ V.1 ∧ C.vl V (f ^ n) = C.vl V f ^ n := by
  have := C.placeValue_aeval hF hΩ V hf (X ^ n)
  simpa using this

theorem valuation_eq_one_of_placeValue_ne_zero₂ (hF : B.IsFunField Ω C.F) (hΩ : IsAlgClosed Ω) (V : C.CurvePlace₂) {f : C.F}
    (hf : f ∈ V.1) (h0 : C.vl V f ≠ 0) : V.1.valuation f = 1 := by
  obtain ⟨hi, -⟩ := C.inv_mem_and_placeValue_inv_of_ne_zero hF hΩ V hf h0
  have h1 : V.1.valuation f ≤ 1 := (V.1.valuation_le_one_iff f).2 hf
  have h2 : V.1.valuation f⁻¹ ≤ 1 := (V.1.valuation_le_one_iff _).2 hi
  have hne : f ≠ 0 := by
    rintro rfl
    exact h0 (C.placeValue_zero hF hΩ V)
  rw [map_inv₀] at h2
  have hpos : V.1.valuation f ≠ 0 := by simpa using hne
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hpos)).1 h2)

end Cv

end PadicSections.G.ThetaVarieties
