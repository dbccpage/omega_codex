import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem normalised_automorphism_lemma_of_centralizer : FreePairCentralizer → NormalisedAutomorphismLemma := by
  intro hCE p _ P _ _ _ A σ u q f f' ⟨_, a1, a2, a3, a4⟩ ⟨_, b1, b2, b3, b4⟩
  obtain ⟨cx, cy⟩ := hCE p P A
  have hx := b3 (↑u⁻¹)
  have hy := b4 (↑u⁻¹)
  simp only [MulAut.mul_apply, MulAut.conj_apply] at hx hy
  rw [a3] at hx
  rw [a4] at hy
  simp only [Units.mul_inv] at hx hy
  obtain ⟨t, rfl⟩ := cx q (by rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul]; exact hx)
  obtain ⟨r, hr⟩ := cy (f'⁻¹ * A.x t * f) (by
    rw [Commute, SemiconjBy]
    calc _ = f'⁻¹ * (A.x t * (f * A.y (ofAdd 1) * f⁻¹) * (A.x t)⁻¹) * A.x t * f := by group
      _ = _ := by rw [hy]; group)
  have e1 := congrArg A.ex hr
  have e2 := congrArg A.ey hr
  simp only [map_mul, map_inv, a1, a2, b1, b2, A.xx, A.xy, A.yx, A.yy, inv_one, one_mul, mul_one] at e1 e2
  subst e1 e2
  simp only [map_one, mul_one, inv_mul_eq_one] at hr
  exact ⟨map_one _, hr.symm⟩
end ProPGrothendieck.MeasureValuedCocycles
