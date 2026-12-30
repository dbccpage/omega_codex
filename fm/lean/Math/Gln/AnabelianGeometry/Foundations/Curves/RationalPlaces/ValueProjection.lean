import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue

noncomputable section

namespace PadicSections.G.ThetaVarieties

set_option linter.unusedSectionVars false

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (C : Cv K Ω)
  (hF : B.IsFunField Ω C.F)

theorem smul_mem_place₂ (V : C.CurvePlace₂) (a : Ω) {e : C.F} (he : e ∈ V.1) : a • e ∈ V.1 := by
  rw [Algebra.smul_def]; exact V.1.mul_mem _ _ (V.2.1 a) he

theorem sum_smul_mem_place (V : C.CurvePlace₂) {n : ℕ} (a : Fin n → Ω) (e : Fin n → C.F)
    (he : ∀ i, e i ∈ V.1) : ∑ i, a i • e i ∈ V.1 :=
  sum_mem fun i _ => smul_mem_place₂ C V (a i) (he i)

include hF in
theorem placeValue_sum_smul (V : C.CurvePlace₂) {n : ℕ} (a : Fin n → Ω) (e : Fin n → C.F)
    (he : ∀ i, e i ∈ V.1) : C.vl V (∑ i, a i • e i) = ∑ i, a i * C.vl V (e i) := by
  classical
  have key : ∀ s : Finset (Fin n),
      C.vl V (∑ i ∈ s, a i • e i) = ∑ i ∈ s, a i * C.vl V (e i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := C.placeValue_algebraMap₂ hF ‹_› V 0
      rwa [map_zero] at this
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        C.placeValue_add₂ hF ‹_› V (smul_mem_place₂ C V _ (he j))
          (sum_mem fun i _ => smul_mem_place₂ C V _ (he i)), ih, Algebra.smul_def,
        C.placeValue_mul₃ hF ‹_› V (V.2.1 _) (he j), C.placeValue_algebraMap₂ hF ‹_› V]
  exact key Finset.univ

include hF in
theorem placeValue_sum_projection_smul (L : IntermediateField K Ω) (π : Ω →ₗ[L] L) (V : C.CurvePlace₂) {n : ℕ}
    (γ : Fin n → Ω) (e : Fin n → C.F) (he : ∀ i, e i ∈ V.1) (hL : ∀ i, C.vl V (e i) ∈ L) :
    C.vl V (∑ i, ((π (γ i) : L) : Ω) • e i) = ((π (C.vl V (∑ i, γ i • e i)) : L) : Ω) := by
  rw [placeValue_sum_smul C hF V _ e he, placeValue_sum_smul C hF V _ e he]
  have h1 : ∑ i, γ i * C.vl V (e i) = ∑ i, (⟨C.vl V (e i), hL i⟩ : L) • γ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    simp [mul_comm]
  rw [h1, map_sum]
  simp only [map_smul, smul_eq_mul]
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end PadicSections.G.ThetaVarieties
