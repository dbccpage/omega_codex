import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem normalised_automorphism_filtration : NormalisedAutomorphismFiltration := by
  intro p _ P _ _ _ A Λ j
  refine ⟨fun σ f ⟨hσ, _, _, hx, hy⟩ hf g => ?_, fun f hf he k r => ?_⟩
  · let H : Subgroup P :=
      { carrier := {g | g⁻¹ * σ g ∈ Λ.F (j + 1)}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          have := mul_mem ((Λ.no (j + 1)).conj_mem _ ha b⁻¹) hb
          change _ ∈ Λ.F (j + 1)
          convert this using 1
          rw [map_mul]; group
        inv_mem' := fun {a} ha => by
          have := (Λ.no (j + 1)).conj_mem _ (inv_mem (show _ ∈ Λ.F (j + 1) from ha)) a
          change _ ∈ Λ.F (j + 1)
          convert this using 1
          rw [map_inv]; group }
    have hc : IsClosed (H : Set P) := (Λ.cl (j + 1)).preimage (f := fun g => g⁻¹ * σ g) (continuous_inv.mul hσ)
    have hle : Subgroup.closure {A.x (ofAdd 1), A.y (ofAdd 1)} ≤ H := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · change _ ∈ Λ.F (j + 1)
        rw [hx]; simp
      · change _ ∈ Λ.F (j + 1)
        have := Λ.comm j _ (inv_mem (show A.y (ofAdd 1) ∈ A.N from A.xy _)) f hf
        rw [hy]
        convert this using 1
        simp [mul_assoc]
    exact closure_minimal hle hc (A.gen g)
  · have hE : A.ActsOnConjugateGenerators (A.y.comp A.ey).toMonoidHom 1 fun _ => 0 :=
      ⟨(A.y.comp A.ey).continuous_toFun, fun f _ => A.xy _, fun t => ⟨1, one_mem _, by
        change A.y (A.ey _) = _
        simp [FreePair₂.Y, A.yx, A.yy]⟩⟩
    have h := (Λ.en _ _ _ hE j f hf).2 k (LocallyConstant.const _ r) (LocallyConstant.const _ r) (fun t => by simp)
    have h1 := Λ.mul j k (LocallyConstant.const _ r) 1 (one_mem _) 1 (one_mem _)
    rw [← h, show (A.y.comp A.ey).toMonoidHom f = 1 by change A.y (A.ey f) = 1; rw [he, map_one]]
    simpa using h1
end ProPGrothendieck.MeasureValuedCocycles
