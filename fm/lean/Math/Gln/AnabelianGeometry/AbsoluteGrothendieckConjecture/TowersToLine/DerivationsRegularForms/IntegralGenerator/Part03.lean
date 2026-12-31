import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.IntegralGenerator.Part02

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial
noncomputable section

variable {CC : Type} [NormedField CC] [CharZero CC] (K : Subfield CC)

theorem exists_integral_generator_prime_pow_mul (p : ℕ) [Fact p.Prime] (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {a : CC} (ha : IsIntegral K a) :
    ∃ (x0 : CC) (F : CC[X]), GaussFieldAbelConverse.GenOver K (Subfield.closure ((K : Set CC) ∪ {x0})) x0 F ∧
      IntermediateField.adjoin K {x0} = IntermediateField.adjoin K {a} ∧ ∃ N : ℕ, x0 = (p : CC) ^ N * a := by
  classical
  set P := minpoly K a with hPdef
  have hP : P.Monic := minpoly.monic ha
  set B : ℝ := 1 + ∑ i ∈ Finset.range (P.natDegree + 1), ‖algebraMap K CC (P.coeff i)‖
  have hB0 : 0 ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖algebraMap K CC (P.coeff i)‖ :=
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hB : ∀ i ∈ Finset.range (P.natDegree + 1), ‖algebraMap K CC (P.coeff i)‖ ≤ B := fun i hi => by
    have := Finset.single_le_sum (f := fun i => ‖algebraMap K CC (P.coeff i)‖)
      (fun j _ => norm_nonneg _) hi
    linarith
  obtain ⟨N, c, hcN, hc0, hc1, hc⟩ := exists_small_prime_pow_in_subfield K p hp B (by linarith)
  set x0 := algebraMap K CC c * a
  have hadj : IntermediateField.adjoin K {x0} = IntermediateField.adjoin K {a} := adjoin_algebraMap_mul_eq K c hc0
  have hx0 : IsIntegral K x0 := IsIntegral.mul isIntegral_algebraMap ha
  have hdeg : (minpoly K x0).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hx0, ← IntermediateField.adjoin.finrank ha, hadj]
  refine ⟨x0, (P.scaleRoots c).map (algebraMap K CC), ⟨?_, fun n => ⟨?_, ?_⟩, ?_, ?_, rfl⟩, hadj, N, by rw [← hcN]⟩
  · exact ((monic_scaleRoots_iff c).2 hP).map _
  · rw [coeff_map]
    exact (P.scaleRoots c |>.coeff n).2
  · exact norm_coeff_scaleRoots_le_one K hP B hB c hc1 hc n
  · rw [eval_map, ← aeval_def]
    exact scaleRoots_aeval_eq_zero (minpoly.aeval K a)
  · intro q hq0 hqK hqx
    obtain ⟨q', rfl⟩ := exists_map_eq_of_coeff_mem_subfield K q hqK
    have hq'0 : q' ≠ 0 := by
      rintro rfl
      exact hq0 (Polynomial.map_zero _)
    have hq'x : aeval x0 q' = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hqx
    have hle := minpoly.degree_le_of_ne_zero K x0 hq'0 hq'x
    rw [natDegree_map, natDegree_map, natDegree_scaleRoots, ← hdeg]
    exact natDegree_le_natDegree hle

end
end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
