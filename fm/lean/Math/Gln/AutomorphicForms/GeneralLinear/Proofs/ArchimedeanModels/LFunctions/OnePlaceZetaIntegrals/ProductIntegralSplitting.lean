import Mathlib

open MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients

variable {ι : Type} [Fintype ι] {E : Type} [MeasurableSpace E]

def ext (i : ι) (e : E) (Z : {j // ¬ j = i} → E) : ι → E := fun j => if h : j = i then e else Z ⟨j, h⟩

def IntegralOffCoordinate (ν : Measure E) (i : ι) (e : E) (B : (ι → E) → ℂ) : ℂ := ∫ Z, B (ext i e Z) ∂Measure.pi fun _ : {j // ¬ j = i} => ν

theorem split (ν : Measure E) [SigmaFinite ν] (i : ι) (e : E) (a : E → ℂ) (B : (ι → E) → ℂ)
    (hB : ∀ X X' : ι → E, (∀ j, j ≠ i → X j = X' j) → B X = B X') :
    ∫ X, a (X i) * B X ∂Measure.pi (fun _ : ι => ν) = (∫ x, a x ∂ν) * IntegralOffCoordinate ν i e B := by
  have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) (fun j => j = i)
  have h3 := h1.integral_comp' (fun p : ({j // j = i} → E) × ({j // ¬ j = i} → E) => a (p.1 ⟨i, rfl⟩) * B (ext i e p.2))
  have h4 : ∀ X : ι → E, a (X i) * B X = a (((MeasurableEquiv.piEquivPiSubtypeProd (fun _ => E) fun j => j = i) X).1 ⟨i, rfl⟩) *
      B (ext i e ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ => E) fun j => j = i) X).2) := by
    intro X
    congr 1
    apply hB
    intro j hj
    simp [ext, hj, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  simp_rw [h4]
  rw [h3, integral_prod_mul (fun q : {j // j = i} → E => a (q ⟨i, rfl⟩)) (fun Z => B (ext i e Z))]
  congr 1
  have h2 := measurePreserving_funUnique ν {j // j = i}
  rw [← h2.integral_comp' a]
  have h5 : (Subtype.fintype fun j => j = i) = (Unique.fintype : Fintype {j // j = i}) := Subsingleton.elim _ _
  rw [h5]
  rfl

end GeneralLinearForms.Proofs₂.InvariantInnerProductCoefficients
